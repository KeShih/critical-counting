import CritFPTAS.CA1V2_P16K_P3a_cx_Forecast
import CritFPTAS.CA1V2_P16K_P3a_cx_Packing

/-!
# Charging each excluded component once

When a set of darts is peeled, the next dart only removes components
disjoint from all the previously peeled darts. This bounds the total
error by the squared mass of the components carrying contested darts.
Their two pads transfer that mass to the time-site square.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P3acx
open Finset altAgy altAgy.DartHardCore altOpusPI Classical
set_option maxHeartbeats 350000

section Peeling
variable {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D] [DecidableEq Ω]
  (P : Finset Ω) (F : Ω → Finset ι) (hf : ∀ γ ∈ P, (F γ).Nonempty)
  (Q : Ω → Finset D) (r : Ω → ℝ) (δ : ℝ)
local notation "N" => (negGas P F hf Q r)
local notation "C" => (charge P F hf Q r δ)
local notation "b" => (base F r δ)

def charged (γ : Ω) : ℝ := b γ * C (Q γ)
local notation "p₁" => (charged P F hf Q r δ)

lemma charged_nn (hr : ∀ γ ∈ P, 0 ≤ r γ) (γ : Ω) (hγ : γ ∈ P) : 0 ≤ p₁ γ :=
  mul_nonneg (mul_nonneg (hr γ hγ) (Real.exp_pos _).le)
    (zero_le_one.trans (charge_ge_one P F hf Q r δ _))

def removed (B : Finset D) : ℝ := ∑ γ ∈ P.filter (fun γ => ¬Disjoint (Q γ) B), p₁ γ
local notation "L" => (removed P F hf Q r δ)

lemma removed_step (B : Finset D) (q : D) :
    L (insert q B) = L B +
      ∑ γ ∈ P.filter (fun γ => q ∈ Q γ ∧ Disjoint (Q γ) B), p₁ γ := by
  simp only [removed, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun γ _ => ?_
  by_cases hb : Disjoint (Q γ) B <;> by_cases hq : q ∈ Q γ <;>
    simp [disjoint_insert_right,hb,hq]

lemma peel_once (hr : ∀ γ ∈ P, 0 ≤ r γ) (B : Finset D) (q : D) (hq : q ∉ B) :
    C (insert q B) ≤ C B + C B *
      ∑ γ ∈ P.filter (fun γ => q ∈ Q γ ∧ Disjoint (Q γ) B), p₁ γ := by
  let A := fun S => (N).Zavoid B S - (N).Zavoid (insert q B) S
  have ha : altCore.CondForm (P.filter fun γ => q ∈ Q γ ∧ Disjoint (Q γ) B)
      F (fun γ => -(r γ : ℂ)) (fun γ => (N).Zavoid (B ∪ Q γ)) A := by
    intro S
    unfold A
    rw [(N).peel _ q (mem_insert_self q B), erase_insert hq, sub_sub_cancel]
    change (∑ γ ∈ P.filter (fun γ => q ∈ Q γ ∧ Disjoint (Q γ) B ∧ F γ ⊆ S),
      -(r γ : ℂ) * (N).Zavoid (B ∪ Q γ) (S \ F γ)) = _
    simp [filter_filter, and_assoc]
  have he : (N).Zavoid (insert q B) = fun S => (N).Zavoid B S - A S := by
    funext S
    simp [A]
  change Connected.cost (N).Z ((N).Zavoid (insert q B)) δ ≤ _
  rw [he]
  refine (cost_sub_le (N).Z _ _ (N).hZ δ).trans (add_le_add le_rfl
    ((cost_le_condCost (N).hZ ha δ).trans ?_))
  rw [Finset.mul_sum]
  refine sum_le_sum fun γ hγ => ?_
  simp only [norm_neg, Complex.norm_real, Real.norm_of_nonneg (hr γ (mem_filter.mp hγ).1)]
  have hb : 0 ≤ b γ := mul_nonneg (hr γ (mem_filter.mp hγ).1) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (charge_union P F hf Q r δ hr B (Q γ)) hb).trans_eq ?_
  exact mul_left_comm _ _ _

private lemma update_rate {x y a c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h : x - 1 ≤ x * a) (h' : y ≤ x + x * c) :
    y - 1 ≤ y * (a + c) := by
  by_cases hl : 1 ≤ a + c
  · exact (sub_le_self y zero_le_one).trans (le_mul_of_one_le_right hy hl)
  have hstep := mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr (not_le.mp hl).le)
  have hcor := mul_nonneg (mul_nonneg hx hc) (add_nonneg ha hc)
  linarith only [hstep,hcor,h]

lemma charge_removed (hr : ∀ γ ∈ P, 0 ≤ r γ) (B : Finset D) :
    C B - 1 ≤ C B * L B := by
  have hn := charged_nn P F hf Q r δ hr
  have hC (S) := zero_le_one.trans (charge_ge_one P F hf Q r δ S)
  induction B using Finset.induction_on with
  | empty => simp [removed, charge_empty]
  | @insert q B hq ih =>
    rw [removed_step]
    exact update_rate (hC _) (hC _) (sum_nonneg fun γ hγ => hn γ (mem_filter.mp hγ).1)
      (sum_nonneg fun γ hγ => hn γ (mem_filter.mp hγ).1) ih
      (peel_once P F hf Q r δ hr B q hq)

theorem excess_le_mass_square (hr : ∀ γ ∈ P, 0 ≤ r γ) :
    excess P F hf Q r δ ≤ (∑ γ ∈ P.filter (fun γ => (Q γ).Nonempty), p₁ γ) ^ 2 := by
  let T := P.filter (fun γ => (Q γ).Nonempty)
  have hn := charged_nn P F hf Q r δ hr
  have hs (A : Finset D) : L A ≤ ∑ γ ∈ T, p₁ γ := by
    refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ ?_)
      (fun γ hγ _ => hn γ (mem_filter.mp hγ).1)
    intro γ _ hγ
    obtain ⟨q,hq,-⟩ := not_disjoint_iff.mp hγ
    exact ⟨q,hq⟩
  unfold excess
  rw [← sum_filter_of_ne (p := fun γ => (Q γ).Nonempty) (by
    intro γ _ hγ
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, charge_empty, sub_self, mul_zero] at hγ
    contradiction), sq, Finset.sum_mul]
  refine sum_le_sum fun γ hγ => ?_
  have hg := (mem_filter.mp hγ).1
  have hb : 0 ≤ b γ := mul_nonneg (hr γ hg) (Real.exp_pos _).le
  unfold charged
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((charge_removed P F hf Q r δ hr _).trans
    (mul_le_mul_of_nonneg_left (hs _) (zero_le_one.trans (charge_ge_one P F hf Q r δ _)))) hb

end Peeling

section Incidence
variable {t : ℕ} {Ω : Type} (P T : Finset Ω) (F : Ω → Finset (Fin t)) (v : Ω → ℝ)
    (U : Finset ℕ) (k : ℕ)

lemma incidence_cauchy (hsub : T ⊆ P) (hv : ∀ γ ∈ P, 0 ≤ v γ)
    (hk : ∀ γ ∈ T, k ≤ (U ∩ (F γ).image Fin.val).card) :
    ((k : ℝ) * ∑ γ ∈ T, v γ) ^ 2 ≤
      (U.card : ℝ) * ∑ i, (∑ γ ∈ P.filter (fun γ => i ∈ F γ), v γ) ^ 2 := by
  let S := univ.filter (fun i : Fin t => i.val ∈ U)
  let l (i : Fin t) := ∑ γ ∈ P.filter (fun γ => i ∈ F γ), v γ
  have hS : S.card ≤ U.card := by
    rw [← card_image_of_injective S Fin.val_injective]
    exact card_le_card (image_subset_iff.mpr fun i hi => (mem_filter.mp hi).2)
  have hm : (k : ℝ) * ∑ γ ∈ T, v γ ≤ ∑ i ∈ S, l i := by
    unfold l
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine (sum_le_sum fun γ hγ => ?_).trans (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((hk γ hγ).trans ?_)) (hv γ (hsub hγ))
      refine le_trans (card_le_card (show U ∩ (F γ).image Fin.val ⊆
        (univ.filter (fun i : Fin t => i.val ∈ U ∧ i ∈ F γ)).image Fin.val from ?_)) ?_
      · intro n hn
        obtain ⟨hu,hf⟩ := mem_inter.mp hn
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hu,hi⟩,rfl⟩
      · unfold S
        rw [filter_filter]
        exact card_image_le
    · intro γ hγ _
      refine sum_nonneg fun i _ => ?_
      split <;> first | exact hv γ hγ | exact le_rfl
  refine (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun γ hγ => hv γ (hsub hγ))) hm 2).trans ?_
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ : Fin t => (1 : ℝ)) l
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans (mul_le_mul (Nat.cast_le.mpr hS)
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => sq_nonneg (l i)))
    (sum_nonneg fun i _ => sq_nonneg (l i)) (Nat.cast_nonneg _))

end Incidence

theorem excess_le_time {t : ℕ} {D Ω : Type} [DecidableEq D] [DecidableEq Ω]
    (P : Finset Ω) (F : Ω → Finset (Fin t)) (hf : ∀ γ ∈ P, (F γ).Nonempty)
    (Q : Ω → Finset D) (r : Ω → ℝ) (δ : ℝ) (U : Finset ℕ) (k : ℕ)
    (hr : ∀ γ ∈ P, 0 ≤ r γ) (hk : 0 < k)
    (hsize : ∀ γ ∈ P, (Q γ).Nonempty → k ≤ (U ∩ (F γ).image Fin.val).card)
    (hu : (U.card : ℝ) ≤ (k : ℝ) ^ 2 * SCCube.b20C δ) :
    excess P F hf Q r δ ≤ SCCube.b20C δ * ∑ i, site P F hf Q r δ i ^ 2 := by
  let T := P.filter (fun γ => (Q γ).Nonempty)
  have h := incidence_cauchy P T F (charged P F hf Q r δ) U k
    (filter_subset _ _) (charged_nn P F hf Q r δ hr)
    (fun γ hγ => (mem_filter.mp hγ).2 |> hsize γ (mem_filter.mp hγ).1)
  rw [mul_pow] at h
  refine (excess_le_mass_square P F hf Q r δ hr).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ) ^ 2 by positivity)
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right hu (sum_nonneg fun i _ => sq_nonneg _))


private lemma square_budget {m k U S B e : ℝ} (hk : 0 < k) (he : 0 ≤ e) (hs : 0 ≤ S)
    (hm : (k * m) ^ 2 ≤ U * S) (ht : B * S ≤ e)
    (hu : U ≤ k ^ 2 * B * e) : m ≤ e := by
  have h : (k * m) ^ 2 ≤ (k * e) ^ 2 := by
    calc
      _ ≤ k ^ 2 * B * e * S := hm.trans (mul_le_mul_of_nonneg_right hu hs)
      _ = (k ^ 2 * e) * (B * S) := by ring
      _ ≤ (k ^ 2 * e) * e := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hk
  exact (le_abs_self _).trans ((sq_le_sq.mp h).trans_eq (abs_of_nonneg (mul_nonneg hk.le he)))

theorem mass_le_time {t : ℕ} {D Ω : Type} [DecidableEq D] [DecidableEq Ω]
    (P T : Finset Ω) (F : Ω → Finset (Fin t)) (hf : ∀ γ ∈ P, (F γ).Nonempty)
    (Q : Ω → Finset D) (r : Ω → ℝ) (δ : ℝ) (U : Finset ℕ) (k : ℕ)
    (hr : ∀ γ ∈ P, 0 ≤ r γ) (hk : 0 < k) (hδ : 0 ≤ δ)
    (hsub : T ⊆ P) (hsize : ∀ γ ∈ T, k ≤ (U ∩ (F γ).image Fin.val).card)
    {e : ℝ} (he : 0 ≤ e)
    (ht : SCCube.b20C δ * ∑ i, site P F hf Q r δ i ^ 2 ≤ e)
    (hu : (U.card : ℝ) ≤ (k : ℝ) ^ 2 * SCCube.b20C δ * e) : ∑ γ ∈ T, r γ ≤ e := by
  have h := incidence_cauchy P T F (charged P F hf Q r δ) U k hsub
    (charged_nn P F hf Q r δ hr) hsize
  refine le_trans (sum_le_sum fun γ hγ => ?_) (square_budget
    (Nat.cast_pos.mpr hk) he (sum_nonneg fun i _ => sq_nonneg _) h ht hu)
  have hp := hr γ (hsub hγ)
  exact (le_mul_of_one_le_right hp (Real.one_le_exp
    (mul_nonneg hδ (Nat.cast_nonneg (F γ).card)))).trans
    (le_mul_of_one_le_right (mul_nonneg hp (Real.exp_pos _).le)
      (charge_ge_one P F hf Q r δ (Q γ)))

section Concrete
open AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "g₀" => (PhiConst2.g (Plan.block L₀))
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "F₀" => (cutOptF hd Q ε h p x w)
local notation "U₀" => (space x w g₀)

lemma component_size (γ : Γ) :
    g₀ + 1 ≤ (U₀ ∩ (F₀ γ).image Fin.val).card := by
  let i : Fin γ.1.1.2.length := ⟨0,List.length_pos_iff.mpr γ.2.2.1⟩
  refine le_trans ?_ (card_le_card (pad_subset hd Q ε h p x w γ i))
  rw [pad_size]
  exact Nat.le_add_right _ _

lemma link_size (hr : 1 ≤ p.R) (γ : Γ) (hγ : γ ∈ u4EOptComps hd Q ε h p x w) :
    2 * (g₀ + 1) ≤ (U₀ ∩ (F₀ γ).image Fin.val).card := by
  obtain ⟨_,hl,hrows⟩ := mem_filter.mp hγ
  obtain ⟨I,hI⟩ := List.length_eq_one_iff.mp hl
  have hi : I ∈ γ.1.1.2 := hI ▸ List.mem_cons_self
  obtain ⟨hs,q,hq,g,k,hlink⟩ := hrows I hi
  have hdc := (P2cx.placed_valid hd Q ε h p x w γ).1
  rw [hI] at hdc
  have hg := stretch_span hd Q ε h p x w hr γ hi
    (fun hn => undecorate_link hd Q ε h p x w hdc hn hq (hs q hq) g k hlink)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
  refine le_trans ?_ (card_le_card (pad_subset hd Q ε h p x w γ i))
  rw [pad_size]
  change (D4.placed γ.1.1.2 i).base.first + g₀ < (D4.placed γ.1.1.2 i).base.last at hg
  omega

end Concrete
end CritFPTAS.CA1V2J.P16.P16K.P3acx
end
