import CritFPTAS.CA1V2_P16K3_LinkDiscount
import CritFPTAS.CA1V2_P16K3_LinkCode

/-! Discounts for arbitrary sets of stopped menus. The constant all-static code
is allowed, so no positive lower bound on the number of corrections is needed. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkSum
open Finset
set_option autoImplicit false
set_option maxHeartbeats 450000

theorem discount_unmarked {I J L X : Type} [Fintype I] [DecidableEq I]
    [DecidableEq J] [DecidableEq L]
    (s : Finset X) (code : X → I → L) (base : L) (extra : I → Finset L)
    (W : I → L → ℝ) (R : I → ℝ)
    (f : I → J) (hf : Function.Injective f) (M : J → ℝ) (S : X → Finset J)
    (hc : ∀ x ∈ s, ∀ i, f i ∈ S x)
    (hn : ∀ i c, 0 ≤ W i c) (hr : ∀ i, 0 ≤ R i)
    (he : ∀ i, base ∉ extra i)
    (hs : ∀ i, ∑ c ∈ extra i, W i c ≤ M (f i) * R i)
    (hi : Set.InjOn code (s : Set X))
    (hm : ∀ x ∈ s, ∀ i, code x i ∈ insert base (extra i)) :
    (∑ x ∈ s, Real.exp (-(∑ j ∈ S x, charge (M j))) * ∏ i, W i (code x i)) ≤
      ∏ i, (W i base + R i) := by
  classical
  let b (i : I) := max 1 (M (f i))
  have hb1 (i : I) : 1 ≤ b i := le_max_left _ _
  have hb0 (i : I) : 0 < b i := zero_lt_one.trans_le (hb1 i)
  let V (i : I) (c : L) := (b i)⁻¹ * W i c
  have hv (i : I) (c : L) : 0 ≤ V i c := mul_nonneg (inv_pos.mpr (hb0 _)).le (hn _ _)
  let menu (i : I) := insert base (extra i)
  have hsum (i : I) : ∑ c ∈ menu i, V i c ≤ W i base + R i := by
    unfold menu
    rw [sum_insert (he i)]
    refine add_le_add (mul_le_of_le_one_left (hn _ _) (inv_le_one_of_one_le₀ (hb1 i))) ?_
    unfold V
    rw [← mul_sum]
    exact (inv_mul_le_iff₀ (hb0 i)).mpr
      ((hs i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hr i)))
  refine le_trans ?_ (prod_le_prod₀ (fun i _ => sum_nonneg fun c _ => hv i c)
    (fun i _ => hsum i))
  rw [prod_univ_sum menu V]
  let out (t : I → L) := ∏ i, V i (t i)
  refine le_trans (b := ∑ x ∈ s, out (code x)) (sum_le_sum fun x hx => ?_) ?_
  · unfold out V
    rw [prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (at_sites f hf M (S x) (hc x hx))
      (prod_nonneg fun i _ => hn _ _)
  · rw [← sum_image hi]
    apply sum_le_sum_of_subset_of_nonneg
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact Fintype.mem_piFinset.mpr (hm x hx)
    · exact fun t _ _ => prod_nonneg fun i _ => hv i _

theorem discount_fibre_unmarked {I J L X : Type} [Fintype I] [DecidableEq I]
    [DecidableEq J] [DecidableEq L]
    (s : Finset X) (code : X → I → L) (base : L) (extra : I → Finset L)
    (W : I → L → ℝ) (g : I → ℕ) (N : X → ℝ)
    {P T B₀ B₁ Y : ℝ} (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hB₁ : 0 ≤ B₁) (hY : 0 ≤ Y)
    (f : I → J) (hf : Function.Injective f) (M : J → ℝ) (S : X → Finset J)
    (hc : ∀ x ∈ s, ∀ i, f i ∈ S x)
    (hn : ∀ i c, 0 ≤ W i c) (he : ∀ i, base ∉ extra i)
    (hp : ∀ i, W i base ≤ B₀ * Y ^ g i)
    (hs : ∀ i, ∑ c ∈ extra i, W i c ≤ M (f i) * (B₁ * Y ^ g i))
    (hi : Set.InjOn code (s : Set X))
    (hm : ∀ x ∈ s, ∀ i, code x i ∈ insert base (extra i))
    (hraw : ∀ x ∈ s, N x ≤ P * T * ∏ i, W i (code x i)) :
    (∑ x ∈ s, Real.exp (-(∑ j ∈ S x, charge (M j))) * N x) ≤
      P * (∏ i, (B₀ + B₁) * Y ^ g i) * T := by
  have h1 := discount_unmarked s code base extra W (fun i => B₁ * Y ^ g i)
    f hf M S hc hn (fun i => mul_nonneg hB₁ (pow_nonneg hY _)) he hs hi hm
  have h2 := h1.trans (prod_le_prod₀
    (fun i _ => add_nonneg (hn i _) (mul_nonneg hB₁ (pow_nonneg hY _)))
    (fun i _ => show W i base + B₁ * Y ^ g i ≤ (B₀ + B₁) * Y ^ g i by
      rw [add_mul]
      exact add_le_add (hp i) le_rfl))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h2 (mul_nonneg hP hT)).trans_eq
    (mul_right_comm P T _))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  exact (mul_le_mul_of_nonneg_left (hraw x hx) (Real.exp_pos _).le).trans_eq (mul_left_comm _ _ _)

end CritFPTAS.CA1V2J.P16.P16K3.LinkSum

namespace CritFPTAS.CA1V2J.P16.P16K3.LinkForm
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P16 altAgy altAgy.W2
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option autoImplicit false
variable {d : ℕ}

/-- Code injectivity and menu membership are independent of the presence of any correction. -/
theorem code_all (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    (z : P12.Profile d) (j : Fin x.t) (idx : P21.Path.Index d x.t) (s : Fin d) (tb : CTerm)
    (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (hS : ∀ y ∈ S, FreeIso L p x y.1 y.2 ∧ [y.2] ∈ D4.decorate L p x w [y.2.hist] ∧
      isOptPart L p x y.2 ∧ NoShort y.2 ∧ P12.FitsProfile y.2 z ∧
      y.1 = idx ∧ y.2.recd.base.tmark = j.val ∧ y.2.recd.base.tslot = s ∧
      (tags y.2).getLast? = some tb) :
    Set.InjOn (code z) (S : Set (P21.Path.Index d x.t × Part d x.t)) ∧
      (∀ y ∈ S, ∀ i, code z y i ∈ insert CTerm.static (extra x w z j i)) := by
  have htag (y : P21.Path.Index d x.t × Part d x.t) (hy : y ∈ S) :
      tags y.2 = List.ofFn (code z y) ++ [tb] := by
    obtain ⟨_, hd', ho, hn, hf, _, _, _, htb⟩ := hS y hy
    obtain ⟨front, qb, hh⟩ := rows_of_decorate hd' ho hn
    rw [hh.tags hf y.1] at htb ⊢
    simp only [List.getLast?_concat, Option.some.injEq] at htb
    rw [htb]
  constructor
  · intro y hy y' hy' he
    obtain ⟨hF, hd₁, ho, hn, _, hi, _, hs, _⟩ := hS y hy
    obtain ⟨hF', hd₂, ho', hn', _, hi', _, hs', _⟩ := hS y' hy'
    have hind := hi.trans hi'.symm
    refine Prod.ext hind (unique_of_idx_tslot_tags hd L p x hr hg w hF.1 hF.2.1
      (by rw [hind]; exact hF'.2.1) hd₁ hd₂ ho ho' hn hn' (hs.trans hs'.symm) ?_)
    rw [htag y hy, htag y' hy', he]
  · intro y hy i
    obtain ⟨hF, hd', ho, hn, hf, _, htm, _⟩ := hS y hy
    obtain ⟨_, _, _, hp, _, front, qb, hh⟩ :=
      part_structure hd L p x hr hg w hF.1 hF.2.1 hd' ho hn
    exact (hh.issue_spec hf hp htm y.1 i).2.2.2.2.2

end CritFPTAS.CA1V2J.P16.P16K3.LinkForm
end
