import CritFPTAS.CA1V2_P16_Readers
import CritFPTAS.CA1V2_P16_Outer

/-!
# P16. Charging a required placement at sparse stop masks

The private integral is estimated only after recombination of the two
Taylor pieces. One common tail and one supported stop mask per active
incidence suffice. No factor counting masks, slices of the Fourier
cube or hidden trials appears in the price.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Readers
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi D8 P7 SCShort
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
variable {d m : ℕ}

lemma cdf_mem {ρ : ℝ → ℝ} (h : ThDensOK ρ) (r : ℝ) : thCDF ρ r ∈ Set.Icc (0 : ℝ) 1 := by
  have hi := h.2.2.2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at hi
  · have hint : Integrable ρ := Integrable.of_integral_ne_zero (hi.trans_ne one_ne_zero)
    refine ⟨integral_nonneg h.2.1,?_⟩
    exact (setIntegral_le_integral hint (Filter.Eventually.of_forall h.2.1)).trans hi.le
  · exact fun t ht => of_not_not fun hn => ht (h.2.2.1 t hn)

variable (L : Plan d) (p : Par) (x : Instc d) (a : Request x) (D : Labels x)

lemma prob_nn (hr : ThDensOK L.block.thDens) (B : Mask d) :
    0 ≤ stoppedProb L x a D B := by
  refine prod_nonneg fun j _ => ?_
  dsimp only
  split
  · exact (cdf_mem hr _).1
  · exact sub_nonneg.mpr (cdf_mem hr _).2

lemma prob_one : ∑ B ∈ (roots L x a).powerset, stoppedProb L x a D B = 1 := by
  let f := fun i => thCDF L.block.thDens (P8.mass L x a D i)
  let g := fun i => 1 - f i
  have hp (B) (hB : B ⊆ roots L x a) :
      stoppedProb L x a D B = (∏ j ∈ B, f j) * ∏ j ∈ roots L x a \ B, g j := by
    unfold stoppedProb
    rw [← prod_sdiff hB,mul_comm]
    exact congrArg₂ (· * ·) (prod_congr rfl fun j hj => if_pos hj)
      (prod_congr rfl fun j hj => if_neg (mem_sdiff.mp hj).2)
  rw [sum_congr rfl (fun B hb => hp B (mem_powerset.mp hb)),← prod_add]
  simp [g]

lemma positive_mask :
    ∃ B ∈ (roots L x a).powerset, 0 < stoppedProb L x a D B := by
  by_contra! h
  have hz := sum_nonpos h
  rw [prob_one] at hz
  exact one_pos.not_ge hz

/-- The largest supported coefficient controls the averaged coefficient,
with no loss even if the joint distribution has zero atoms. -/
theorem select_mask (hr : ThDensOK L.block.thDens) (η : Ω L p x) (v : ℂ) :
    ∃ B ∈ (roots L x a).powerset, stoppedProb L x a D B ≠ 0 ∧
      ‖∑ A ∈ (roots L x a).powerset,
        (stoppedProb L x a D A : ℂ) * D8.change L p x η a A v‖ ≤
          ‖D8.change L p x η a B v‖ := by
  classical
  obtain ⟨A,hA,hp⟩ := positive_mask L x a D
  let S := (roots L x a).powerset.filter fun B => 0 < stoppedProb L x a D B
  have hn : S.Nonempty := ⟨A,mem_filter.mpr ⟨hA,hp⟩⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image S (fun B => ‖D8.change L p x η a B v‖) hn
  refine ⟨B,(mem_filter.mp hB).1,(mem_filter.mp hB).2.ne', (norm_sum_le _ _).trans ?_⟩
  refine le_trans ?_ (le_of_eq (show
    (∑ A ∈ (roots L x a).powerset, stoppedProb L x a D A * ‖D8.change L p x η a B v‖) = _
      by rw [← sum_mul,prob_one,one_mul]))
  refine sum_le_sum fun C hC => ?_
  have hc := prob_nn L x a D hr C
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  rcases hc.eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (hmax C (mem_filter.mpr ⟨hC,he⟩)) hc

section Select
variable (w : Word d x.t) (c : List (Part d x.t))
    (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "a₀" => (reader x w c hd)
local notation "D₀" => (deliveries x w c)

def Concrete (j : Occ x c) (B : Mask d) : Prop :=
  B ∈ (roots L₀ x (a₀ j)).powerset ∧
  stoppedProb L₀ x (a₀ j) D₀ B ≠ 0 ∧
  P8.Sparse L₀ x (a₀ j) (D8.stopped L₀ x (a₀ j) B)

def product (y : Ω L₀ p x) (v : ℂ) (B : Occ x c → Mask d) : ℂ :=
  fixedProduct L₀ p x w c hd y *
    ∏ j ∈ activeReaders L₀ p x w c hd y, D8.change L₀ p x y (a₀ j) (B j) v

theorem select_product (y : Ω L₀ p x) (v : ℂ) :
    ∃ B, (∀ j, Concrete x w c hd Q ε h j (B j)) ∧
      ‖stoppedRows L₀ p x w c hd y v‖ ≤ ‖product p x w c hd Q ε h y v B‖ := by
  have hr : ThDensOK (L₀).block.thDens := by
    obtain ⟨_,_,_,_,_,_,_,_,h1,h2,h3,h4,_⟩ := (P6.grid hd Q ε h p x).2.1
    exact ⟨h1,h2,h3,h4⟩
  choose B hB hp hm using fun j => select_mask L₀ p x (a₀ j) D₀ hr y v
  refine ⟨B,fun j => ⟨hB j,hp j,P8.sparse_stopped L₀ x (a₀ j) D₀ _ hd
    (P8.plan_decay hd Q ε h) hr (hp j)⟩,?_⟩
  rw [stoppedRows,product,norm_mul,norm_mul,norm_prod,norm_prod]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun j _ => hm j)) (norm_nonneg _)

theorem select_tail (η : D6.Sample L₀ p x) (b : D7.Cover L₀ p x) (v : ℂ) :
    ∃ t B, (∀ j, Concrete x w c hd Q ε h j (B j)) ∧
      ‖averagedRows p x w c hd Q ε h η b v‖ ≤
        ‖product p x w c hd Q ε h (atTail L₀ p x η b t) v B‖ := by
  classical
  have := tail_prob L₀ p x
  let F t := stoppedRows L₀ p x w c hd (atTail L₀ p x η b t) v
  have hn : (univ : Finset (Tail L₀ p x)).Nonempty :=
    ⟨(P8.basePoint L₀ p x).2.2.2,mem_univ _⟩
  obtain ⟨t,_,ht⟩ := exists_max_image univ (fun t => ‖F t‖) hn
  obtain ⟨B,hB,hc⟩ := select_product p x w c hd Q ε h (atTail L₀ p x η b t) v
  refine ⟨t,B,hB,le_trans ?_ hc⟩
  exact (norm_integral_le_of_norm_le_const (μ := tailLaw L₀ p x) (f := F)
    (Filter.Eventually.of_forall fun s => ht s (mem_univ _))).trans (by simp [F])

end Select
section Required
open Witness Copies
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (placements L₀ p x w)
local notation "S₀" => (signature hd Q ε h p x w)
local notation "k₀" => (label hd Q ε h p x w)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "B₀" => (D0.base0 hd ε h)
local notation "a₀" => (Exists.choose (D0.activity hd ε h))
local notation "W₀" => (wt (SCB25.permBare x.P w) B₀ (SCB25.KBDTol.ρ τ₀))
local notation "b₀" => (divisor hd ε h)

def reserve (i : Fin (C₀).length) : ℝ :=
  let n := Copies.order (uGrade ((C₀).get i))
  let k := (S₀ i).val.card
  let s := (support (k₀ i)).card
  (((τ₀).q ^ s * a₀ ^ (n - (k+s))) / (B₀ ^ (1+k) * b₀ ^ n)) *
    Real.exp ((zGrade ((C₀).get i) : ℝ) * D0.tube hd ε h)

/-- A required coefficient admits a sparse witness at the D0 activity
after removal of the decoration weight. Optional sums are not expanded
using this inequality. -/
theorem required (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (b : D7.Cover L₀ p x) {u : U3}
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (v : ℂ)
    (i : Fin (C₀).length)
    (hm : ∀ t, Coherent L₀ p x w ((C₀).get i) hd (atTail L₀ p x η b t)) :
    let l := (C₀).get i
    ∃ t B, (∀ j, Concrete x w l hd Q ε h j (B j)) ∧
      ‖core hd Q ε h p x η b u z v w i / (W₀ (S₀ i) : ℂ)‖ ≤
        reserve hd Q ε h p x w i * (‖outer L₀ p x w l η b‖ *
          ‖product p x w l hd Q ε h (atTail L₀ p x η b t) v B‖) := by
  dsimp only
  obtain ⟨t,B,hB,hc⟩ := select_tail p x w ((C₀).get i) hd Q ε h η b v
  refine ⟨t,B,hB,?_⟩
  have ha := occurrence hd ε h Q p x w hx (x.P.sdl_bareLive_of_live w hw) hu hz i
  rw [core_eq p x w hd Q ε h hx hw η b u z v i hm,mul_div_right_comm,norm_mul,norm_mul]
  exact mul_le_mul ha (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
    (by positivity) ((norm_nonneg _).trans ha)

/-- After summing the private trials and the two Taylor pieces, the full
pinned coefficient is charged one joint labelling weight per record. -/
theorem pinned_of_coherent (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (b : D7.Cover L₀ p x) {u : U3}
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (v : ℂ)
    (θ : Fin x.t → Fin m) (i : Fin (C₀).length)
    (hm : ∀ t, Coherent L₀ p x w ((C₀).get i) hd (atTail L₀ p x η b t)) :
    let l := (C₀).get i
    ∃ t B, (∀ j, Concrete x w l hd Q ε h j (B j)) ∧
      ‖core hd Q ε h p x η b u z v w i * Copies.scalar Q L₀ p x.P w θ l /
        (W₀ (S₀ i) : ℂ)‖ ≤ reserve hd Q ε h p x w i *
          ((l.map (Outer.price L₀ p x w η.1)).prod *
          ‖product p x w l hd Q ε h (atTail L₀ p x η b t) v B‖) := by
  dsimp only
  obtain ⟨t,B,hB,ha⟩ := required hd Q ε h p x w hx hw η b hu hz v i hm
  have hr : 0 ≤ reserve hd Q ε h p x w i :=
    le_trans (norm_nonneg _) (occurrence hd ε h Q p x w hx
      (x.P.sdl_bareLive_of_live w hw) hu hz i)
  refine ⟨t,B,hB,?_⟩
  rw [mul_div_right_comm,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (scalar_bound Q L₀ p x.P w hd θ _)).trans
    (ha.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hr))
  exact Outer.bound L₀ p x w (Outer.eps_pos hd Q ε h p x)
    (atTail L₀ p x η b (P8.basePoint L₀ p x).2.2.2) _

theorem pinned (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (b : D7.Cover L₀ p x) {u : U3}
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (v : ℂ)
    (θ : Fin x.t → Fin m) (i : Fin (C₀).length) (hm : P7.MassAgreement L₀ p x) :
    let l := (C₀).get i
    ∃ t B, (∀ j, Concrete x w l hd Q ε h j (B j)) ∧
      ‖core hd Q ε h p x η b u z v w i * Copies.scalar Q L₀ p x.P w θ l /
        (W₀ (S₀ i) : ℂ)‖ ≤ reserve hd Q ε h p x w i *
          ((l.map (Outer.price L₀ p x w η.1)).prod *
          ‖product p x w l hd Q ε h (atTail L₀ p x η b t) v B‖) := by
  dsimp only
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hc := P7.coherent_of_mass L₀ p x w ((C₀).get i) hd hw hx.1 hg
    (P6.grid hd Q ε h p x).2.1.2.1 (P7.delta_le hd Q ε h) (List.get_mem C₀ i) hm
  exact pinned_of_coherent hd Q ε h p x w hx hw η b hu hz v θ i (fun _ => hc _)

end Required

end CritFPTAS.CA1V2J.P16.Readers
end
