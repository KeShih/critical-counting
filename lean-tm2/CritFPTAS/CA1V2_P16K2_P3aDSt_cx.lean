import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K2_P3aDSt_cx_Forecast
import CritFPTAS.CA1V2_P16K2_P3aDSt_cx_Terminal

/-!
# Route S time sites, signed estimates

For the square load one must retain signs within each extended support.
For the linear term the issuing table may use the combined contribution
of predicted, stopped, short and multipart rows. The smaller signed prices below
retain both kinds of cancellation. All tables use only the retained view
and cover. A Cauchy–Schwarz estimate pays the linear term on words above
the score threshold in NeedsTable, even for a nonzero policy. The earlier
split into scalar terminal and remainder estimates implies this joint test.
The absolute version TimeCX.of_five has a refuted premise, see the scratch
module CA1V2_P16K2_P3aDSt_cx_Absolute.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

namespace TimeCX

/-- The only terminal tests concern scalar parameters. -/
def TerminalPrice : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T2 hd ε h → T3 hd ε h →
    D0.tube hd ε h * optDegBase hd ε h ≤ 1/2 ∧
    Scalar.C_n16E hd ε h * D0.tube hd ε h ≤ (D0.tolerance hd ε h).χ / 64

section Point
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "E₀" => (scoreE hd Q ε h p x w η a)
local notation "δ₀" => (δK hd ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "R₀" => (rate hd ε h)
local notation "q₀" => (Score.view hd Q ε h p x η)
local notation "b₀" => (cutOptW hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t))
local notation "g₀" => (V2CX.Issue.grades hd Q ε h p x w)
local notation "H₀" => ((univ : Finset Γ) \ n16EOptComps hd Q ε h p x w)

def onSupport (C : Connected.Piece (Site' x)) : Finset Γ :=
  univ.filter fun γ => footprint' L₀ x γ.1.1.2 = C.val

def joined (s : Finset Γ) : ℝ :=
  ∑ k ∈ s.image g₀, gradePrice hd Q ε h k *
    ‖∑ γ ∈ s.filter (fun γ => g₀ γ = k), b₀ γ‖

def joinedLoad (i : Fin (x.t+1)) : ℝ :=
  ∑ C ∈ (univ : Finset (Connected.Piece (Site' x))).filter (fun C => Sum.inl i ∈ C.val),
    Real.exp (δ₀ * C.val.card) * joined hd Q ε h p x w η a (onSupport hd Q ε h p x w C)

def JoinedSquare : Prop :=
  ∑ i, joinedLoad hd Q ε h p x w η a i ^ 2 ≤ R₀ ^ 2 * E₀

def remainder (T : Table d x.t) : ℝ :=
  ∑ k ∈ (H₀).image g₀ ∪ univ.image T.grade, gradePrice hd Q ε h k *
    ‖(∑ γ ∈ (H₀).filter (fun γ => g₀ γ = k), b₀ γ) -
      (∑ b ∈ univ.filter (fun b => T.grade b = k), T.termAt w b)‖

variable (u : U3) (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    (z : ℂ) (hz : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν) (v : ℂ) (θ : Fin x.t → Fin m)
local notation "W₀" => (cutOptW hd Q ε h p x w η a u z v θ)
local notation "Z₀" => (optionalS hd Q ε h p x w η a u z v θ)

/-- With no auxiliary darts, the connected coefficient is the signed
sum on one exact support. Apply the zero-error estimate before taking
any absolute values on the component weights. -/
lemma single_coeff {ι Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq Ω]
    (s : Finset Ω) (F : Ω → Finset ι) (hf : ∀ γ ∈ s, (F γ).Nonempty) (w : Ω → ℂ)
    (C : Connected.Piece ι) :
    Connected.coeff (DartHardCore.mkDartGas s F hf (fun _ => (∅ : Finset PEmpty)) w).Z C.val =
      ∑ γ ∈ s.filter (fun γ => F γ = C.val), w γ := by
  let lo : LinearOrder ι :=
    LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hs := @DartHardCore.mkDartGas_signed_diff_le ι PEmpty Ω _ _ _ _ lo s F hf
    (fun _ => (∅ : Finset PEmpty)) w 0 0 le_rfl (fun q => PEmpty.elim q)
  simp only [card_empty, pow_zero, sub_self, mul_zero, sum_const_zero, zero_mul,
    Real.exp_zero, mul_one] at hs
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    ((single_le_sum (f := fun T : Connected.Piece ι =>
      ‖Connected.coeff (DartHardCore.mkDartGas s F hf (fun _ => (∅ : Finset PEmpty)) w).Z T.val -
        ∑ γ ∈ s.filter (fun γ => F γ = T.val), w γ‖)
      (fun _ _ => norm_nonneg _) (mem_univ C)).trans hs))

lemma coeff_eq (hx : OK (L₀).K ε p x) (hw : x.P.live w) (C : Connected.Piece (Site' x)) :
    Connected.coeff Z₀ C.val = ∑ γ ∈ onSupport hd Q ε h p x w C, W₀ γ := by
  rw [P2cx.Sites.optional_eq hd Q ε h p x w η a u z v θ hx hw]
  exact single_coeff (optCompFinset hd Q ε h p x w) (fun γ => footprint' L₀ x γ.1.1.2)
    (fun γ _ => optF_nonempty_site' x hd Q ε h p w γ)
    (optW hd Q ε h p x w η a u z v θ) C

lemma factor_at (γ : Γ) : W₀ γ = Table.factor u z (g₀ γ) * b₀ γ := by
  rw [order_free]
  exact component_factor hd Q ε h p x w γ η a u z 0 (firstOrder Q x.t)

include hu hz

theorem joined_bound (s : Finset Γ) :
    ‖∑ γ ∈ s, W₀ γ‖ ≤ joined hd Q ε h p x w η a s := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := g₀)
      (show ∀ γ ∈ s, g₀ γ ∈ s.image g₀ from fun γ hγ => mem_image_of_mem _ hγ)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  have he : (∑ γ ∈ s.filter (fun γ => g₀ γ = k), W₀ γ) =
      Table.factor u z k * ∑ γ ∈ s.filter (fun γ => g₀ γ = k), b₀ γ := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun γ hγ => by
      rw [factor_at hd Q ε h p x w η a u z v θ γ,(mem_filter.mp hγ).2]
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right (factor_le hd Q ε h u hu z hz k) (norm_nonneg _)

theorem time_bound (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : JoinedSquare hd Q ε h p x w η a) :
    timeQS hd Q ε h p x w η a u z v θ δ₀ ≤ R₀ ^ 2 * E₀ := by
  unfold timeQS
  refine le_trans ?_ hs
  refine sum_le_sum fun i _ => pow_le_pow_left₀
    (sum_nonneg fun C _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) ?_ 2
  unfold joinedLoad
  refine sum_le_sum fun C _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [coeff_eq hd Q ε h p x w η a u z v θ hx hw C]
  exact joined_bound hd Q ε h p x w η a u hu z hz v θ _

theorem time_paid (hx : OK (L₀).K ε p x) (hw : x.P.live w) (h3 : T3 hd ε h)
    (hs : JoinedSquare hd Q ε h p x w η a) :
    SCCube.b20C δ₀ * timeQS hd Q ε h p x w η a u z v θ δ₀ ≤ (τ₀).χ * E₀ / 72 := by
  have hs' := time_bound hd Q ε h p x w η a u hu z hz v θ hx hw hs
  refine (mul_le_mul_of_nonneg_left hs' (V2CX.b20_pos hd ε h).le).trans ?_
  rw [← mul_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (rate_time hd ε h h3) (P4R.scoreE_nonneg hd Q ε h p x w η a)

theorem terminal_paid_here (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (ht : (L₀).block.g + 1 < x.t) (h₂ : T2 hd ε h) (h₃ : T3 hd ε h)
    (hn : TerminalPrice) :
    (∑ γ ∈ n16EOptComps hd Q ε h p x w, W₀ γ).re ≤ (τ₀).χ * E₀ / 64 := by
  obtain ⟨hr,hc⟩ := hn hd ε h h₂ h₃
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
    ((Scalar.n16EOptComps_sum_le hd Q ε h p x hx ht w hw η a hu hz v θ hr).trans ?_))
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hc (P4R.scoreE_nonneg hd Q ε h p x w η a)

theorem rest_paid (T : Table d x.t)
    (hc : remainder hd Q ε h p x w η a T ≤ (τ₀).χ * E₀ / 16) :
    (∑ γ ∈ H₀, W₀ γ).re ≤ linear (T.eval u z) w + (τ₀).χ * E₀ / 16 := by
  simp_rw [factor_at hd Q ε h p x w η a u z v θ, Table.eval_linear]
  rw [add_comm, ← sub_le_iff_le_add]
  exact (group_price H₀ univ g₀ T.grade b₀ (T.termAt w) (Table.factor u z)
    (gradePrice hd Q ε h) (factor_le hd Q ε h u hu z hz)).trans hc

end Point

section Point
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "E₀" => (scoreE hd Q ε h p x w η a)
local notation "δ₀" => (δK hd ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "R₀" => (rate hd ε h)
local notation "q₀" => (Score.view hd Q ε h p x η)
local notation "b₀" => (cutOptW hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t))
local notation "g₀" => (V2CX.Issue.grades hd Q ε h p x w)
local notation "H₀" => ((univ : Finset Γ) \ n16EOptComps hd Q ε h p x w)

/-- Only words below this score threshold need an approximation by a
predictable sum. The criterion uses the same view as the square estimate. -/
def NeedsTable : Prop :=
  ((τ₀).χ * E₀ / 24)^2 <
    (d : ℝ)^2 * ((x.t+1 : ℕ) : ℝ) * (R₀^2 * E₀)

/-- In the remaining signed test the terminal error is included in its full
grade. This permits cancellations with all other entries at that grade. -/
def fullError (T : Table d x.t) : ℝ :=
  ∑ k ∈ (univ : Finset Γ).image g₀ ∪ univ.image T.grade, gradePrice hd Q ε h k *
    ‖(∑ γ ∈ univ.filter (fun γ => g₀ γ = k), b₀ γ) -
      (∑ b ∈ univ.filter (fun b => T.grade b = k), T.termAt w b)‖

/-- Splitting off selected grades at absolute cost is sufficient for
the joint test. The signed test may be strictly cheaper. -/
lemma split_error {α β ι : Type} [DecidableEq ι] [DecidableEq α] [Fintype α] [Fintype β]
    (s : Finset α) (f : α → ι) (g : β → ι) (v : α → ℂ) (V : β → ℂ)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ k ∈ univ.image f ∪ univ.image g, p k * ‖(∑ i ∈ univ.filter (fun i => f i = k), v i) -
      (∑ j ∈ univ.filter (fun j => g j = k), V j)‖) ≤
    (∑ k ∈ (univ \ s).image f ∪ univ.image g, p k *
      ‖(∑ i ∈ (univ \ s).filter (fun i => f i = k), v i) -
        (∑ j ∈ univ.filter (fun j => g j = k), V j)‖) + ∑ i ∈ s, p (f i) * ‖v i‖ := by
  let U := univ.image f ∪ univ.image g
  have hsub : (univ \ s).image f ∪ univ.image g ⊆ U :=
    union_subset_union (image_mono f (subset_univ _)) (Subset.refl _)
  have hv := sum_subset (f := fun k => p k * ‖(∑ i ∈ (univ \ s).filter (fun i => f i = k), v i) -
      (∑ j ∈ univ.filter (fun j => g j = k), V j)‖) hsub (by
    intro k _ hk
    have ha : (univ \ s).filter (fun i => f i = k) = ∅ := by
      refine eq_empty_of_forall_notMem fun i hi => hk ?_
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mp hi⟩)
    have hb : univ.filter (fun j => g j = k) = ∅ := by
      refine eq_empty_of_forall_notMem fun j hj => hk ?_
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mp hj⟩)
    simp [ha,hb])
  have hi : ∀ i ∈ s, f i ∈ U := fun i _ => mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  rw [hv,← sum_fiberwise_of_maps_to (g := f) hi,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have hs : (∑ i ∈ univ.filter (fun i => f i = k), v i) =
      (∑ i ∈ (univ \ s).filter (fun i => f i = k), v i) +
        (∑ i ∈ s.filter (fun i => f i = k), v i) := by
    simp only [sum_filter]
    exact (sum_sdiff (subset_univ s)).symm
  have hp' : (∑ i ∈ s.filter (fun i => f i = k), p (f i) * ‖v i‖) =
      p k * ∑ i ∈ s.filter (fun i => f i = k), ‖v i‖ := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [hs,add_sub_right_comm,hp',← mul_add]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add le_rfl (norm_sum_le _ _))) (hp _)

theorem fullError_of_split (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (ht : (L₀).block.g + 1 < x.t) (h₂ : T2 hd ε h) (h₃ : T3 hd ε h)
    (hn : TerminalPrice) (T : Table d x.t)
    (hc : remainder hd Q ε h p x w η a T ≤ (τ₀).χ * E₀ / 16) :
    fullError hd Q ε h p x w η a T ≤ (τ₀).χ * E₀ / 12 := by
  have hν := D0.tube_pos hd ε h
  have hχ := (D0.tolerance_pos hd ε h).1
  have hp := P4R.scoreE_nonneg hd Q ε h p x w η a
  let s := n16EOptComps hd Q ε h p x w
  let u : U3 := fun _ => (D0.tube hd ε h : ℂ)
  let z : ℂ := Real.exp (L₀).K.ν
  have hu (i) : ‖u i‖ ≤ (L₀).K.ρu := by
    rw [show u i = (D0.tube hd ε h : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν]
    exact le_rfl
  have hz : ‖z‖ ≤ Real.exp (L₀).K.ν := by
    simp [z,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  obtain ⟨hr,hk⟩ := hn hd ε h h₂ h₃
  have hb : (∑ γ ∈ s, gradePrice hd Q ε h (g₀ γ) * ‖b₀ γ‖) ≤ (τ₀).χ * E₀ / 64 := by
    refine le_trans ?_ ((Scalar.n16EOptComps_sum_le hd Q ε h p x hx ht w hw η a hu hz
      0 (firstOrder Q x.t) hr).trans ?_)
    · refine le_of_eq (sum_congr rfl fun γ _ => ?_)
      rw [factor_at hd Q ε h p x w η a u z 0 (firstOrder Q x.t) γ,norm_mul]
      simp only [gradePrice,Table.factor,u,z,mon,degTotal,norm_mul,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hν,abs_of_pos (Real.exp_pos _),pow_add]
    · rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hk hp
  refine (split_error s g₀ T.grade b₀ (T.termAt w) (gradePrice hd Q ε h)
    (by intro k; unfold gradePrice; positivity)).trans ((add_le_add hc hb).trans ?_)
  linarith only [mul_nonneg hχ.le hp]

lemma policy_sq {d t : ℕ} (hd : 2 ≤ d) (r : Policy d) (w : Word d t) :
    linear r w ^ 2 ≤ (d : ℝ)^2 * t * variation r w := by
  let c := fun j : ℕ => ∑ s, ‖r ((wordToList w).take j) s‖
  have hu : |linear r w| ≤ d * ∑ j ∈ range t, c j := by
    rw [linear_eq_sum_slotMul, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    unfold c
    rw [Finset.mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (slotMul_le hd _ _) (norm_nonneg _)
  have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,mul_pow] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (by
    simpa only [card_range,c,variation] using sq_sum_le_card_mul_sum_sq (s := range t) (f := c))
    (sq_nonneg _))

variable (u : U3) (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    (z : ℂ) (hz : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν) (v : ℂ) (θ : Fin x.t → Fin m)
local notation "W₀" => (cutOptW hd Q ε h p x w η a u z v θ)
local notation "Z₀" => (optionalS hd Q ε h p x w η a u z v θ)

lemma total_le_load (hx : OK (L₀).K ε p x) (hw : x.P.live w) :
    ‖∑ C : Connected.Piece (Site' x), Connected.coeff Z₀ C.val‖ ≤
      ∑ i : Fin (x.t+1), (Connected.system (Site' x)).load δ₀
        (fun C => ‖Connected.coeff Z₀ C.val‖) univ (Sum.inl i) := by
  refine (norm_sum_le _ _).trans ?_
  unfold SCCube.PlacementSys.load
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine sum_le_sum fun C _ => ?_
  have hnn (i : Fin (x.t+1)) :
      0 ≤ if Sum.inl i ∈ (Connected.system (Site' x)).supp C then
        (Connected.system (Site' x)).vw δ₀ (fun c => ‖Connected.coeff Z₀ c.val‖) C
        else 0 := by unfold SCCube.PlacementSys.vw; split <;> positivity
  by_cases he : Connected.coeff Z₀ C.val = 0
  · rw [he,norm_zero]
    exact sum_nonneg fun i _ => hnn i
  rw [coeff_eq hd Q ε h p x w η a u z v θ hx hw C] at he
  obtain ⟨γ,hγ,_⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨i,hi⟩ := cutOptF_nonempty hd Q ε h p x w γ
  have hc : Sum.inl i ∈ (Connected.system (Site' x)).supp C := by
    change Sum.inl i ∈ C.val
    rw [← (mem_filter.mp hγ).2,footprint'_eq_union]
    exact mem_union_left _ (mem_image_of_mem _ hi)
  refine le_trans ?_ (single_le_sum (a := i) (fun j _ => hnn j) (mem_univ i))
  rw [if_pos hc]
  exact le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp (mul_nonneg (δK_pos hd ε h).le (Nat.cast_nonneg _)))

include hu hz

attribute [local irreducible] D0.tube D0.variation D0.envelope D0.tolerance in
theorem linear_paid (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : JoinedSquare hd Q ε h p x w η a) (T : Table d x.t)
    (ht : TableSquare hd Q ε h p x w η a T)
    (he : NeedsTable hd Q ε h p x w η a →
      fullError hd Q ε h p x w η a T ≤ (τ₀).χ * E₀ / 12) :
    (∑ C : Connected.Piece (Site' x), Connected.coeff Z₀ C.val).re ≤
      linear (T.eval u z) w + (τ₀).χ * E₀ / 12 := by
  by_cases hsmall : NeedsTable hd Q ε h p x w η a
  · rw [first_order hd Q ε h p x w η a u z v θ hx hw]
    change optSignedSum hd Q ε h p x w η a u z v θ ≤ _
    rw [signedSum_eq_cut]
    simp_rw [factor_at hd Q ε h p x w η a u z v θ, Table.eval_linear]
    rw [add_comm, ← sub_le_iff_le_add]
    exact (group_price univ univ g₀ T.grade b₀ (T.termAt w) (Table.factor u z)
      (gradePrice hd Q ε h) (factor_le hd Q ε h u hu z hz)).trans (he hsmall)
  have hc := (D0.tolerance_pos hd ε h).1
  have hp := P4R.scoreE_nonneg hd Q ε h p x w η a
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlarge := le_of_not_gt hsmall
  let L := fun i : Fin (x.t+1) => (Connected.system (Site' x)).load δ₀
    (fun C => ‖Connected.coeff Z₀ C.val‖) univ (Sum.inl i)
  have hm : ∑ i, L i ≤ (τ₀).χ * E₀ / 24 := by
    apply le_of_sq_le_sq _ (by positivity)
    have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := L)
    rw [card_univ,Fintype.card_fin] at hcs
    refine hcs.trans (le_trans ?_ hlarge)
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) (by nlinarith only [hd']))
      (time_bound hd Q ε h p x w η a u hu z hz v θ hx hw hs)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hl : -linear (T.eval u z) w ≤ (τ₀).χ * E₀ / 24 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [neg_sq]
    refine (policy_sq hd _ w).trans (le_trans ?_ hlarge)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ x.t)
        (sq_nonneg _)) (table_variation hd Q ε h p x w η a T u hu z hz ht)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hsigned := (Complex.re_le_norm _).trans
    ((total_le_load hd Q ε h p x w η a u z v θ hx hw).trans hm)
  linarith only [hl,hsigned]

end Point

/-- Finite majorants use the coefficients at unit inputs and a fixed order.
The information available when issuing each slot is encoded by Table. -/
def SignedSites : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Regime hd Q ε h p x →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x, JoinedSquare hd Q ε h p x w η a

def SignedTable : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Regime hd Q ε h p x →
  ∃ f : Score.View hd Q ε h p x → D7.Cover (plan hd Q ε h) p x → Table d x.t,
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    let T := f (Score.view hd Q ε h p x η) a
    (∀ w : Word d x.t, Good x w → TableSquare hd Q ε h p x w η a T) ∧
    ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      remainder hd Q ε h p x w η a T ≤
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 16

def SparseTable : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d), Regime hd Q ε h p x →
  ∃ f : Score.View hd Q ε h p x → D7.Cover (plan hd Q ε h) p x → Table d x.t,
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    let T := f (Score.view hd Q ε h p x η) a
    (∀ w : Word d x.t, Good x w → TableSquare hd Q ε h p x w η a T) ∧
    ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      NeedsTable hd Q ε h p x w η a →
      fullError hd Q ε h p x w η a T ≤
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 12

theorem sparseTable_of_split (hrest : SignedTable) (hn : TerminalPrice) : SparseTable := by
  intro d m hd Q ε h p x hreg
  obtain ⟨f,hf⟩ := hrest hd Q ε h p x hreg
  obtain ⟨⟨hx,_,b,_,_,hfree⟩,h₂,h₃⟩ := hreg
  have ht : (plan hd Q ε h).block.g + 1 < x.t := by
    have := room_of_free x b hfree
    omega
  refine ⟨f,fun η hη a => ⟨(hf η hη a).1,?_⟩⟩
  intro w hw hm _
  exact fullError_of_split hd Q ε h p x w η a hx hw ht h₂ h₃ hn _
    ((hf η hη a).2 w hw hm)

end TimeCX

open TimeCX in
theorem p3aDSt_proof_cx (htime : SignedSites) (hrest : SparseTable) : P3aDSt := by
  intro d m hd Q ε h p x h₂ h₃ hx _ hsize _ u _ hu z _ hz v _
  let L := plan hd Q ε h
  by_cases hf : ∃ b : Word d x.t, x.P.live b ∧ maskBare x.P x.n x.T b ≠ 0 ∧
      FreeSite L.block.g x b
  · have hreg : Regime hd Q ε h p x := ⟨⟨hx,hsize,hf⟩,h₂,h₃⟩
    obtain ⟨f,hf⟩ := hrest hd Q ε h p x hreg
    refine ⟨fun q a => gain ((f q a).onSlots u z), ?_, ?_⟩
    · intro η hη a w hw
      let T := f (Score.view hd Q ε h p x η) a
      have he := P4R.scoreE_nonneg hd Q ε h p x w η a
      have htp := table_variation hd Q ε h p x w η a T u hu z hz ((hf η hη a).1 w hw)
      refine (gain_changes hd _ _ (T.onSlots_map u z) w).trans ?_
      change _ ≤ (D0.tolerance hd ε h).ξ * scoreE hd Q ε h p x w η a
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (rate_variation hd ε h) he)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left htp (Nat.cast_nonneg _)
    · intro w hw hm η hη a θ
      let T := f (Score.view hd Q ε h p x η) a
      have he := P4R.scoreE_nonneg hd Q ε h p x w η a
      rw [ext_gain hd,show gain (T.onSlots u z) [] = 0 from rfl, add_zero]
      change _ ≤ gain (T.onSlots u z) ((wordToList w).map rawSlot) + _
      rw [gain_linear _ _ (T.onSlots_map u z) w]
      have hs := htime hd Q ε h p x hreg w hw hm η hη a
      have ht := (hf η hη a).1 w ⟨x.P.sdl_bareLive_of_live w hw,hm⟩
      linarith only [linear_paid hd Q ε h p x w η a u hu z hz v θ hx hw hs T ht
          ((hf η hη a).2 w hw hm),
        time_paid hd Q ε h p x w η a u hu z hz v θ hx hw h₃ hs,
        mul_nonneg (D0.tolerance_pos hd ε h).1.le he]
  · refine ⟨fun _ _ _ => 0, ?_, ?_⟩
    · intro η _ a b _
      rw [changes_zero]
      exact mul_nonneg (D0.tolerance_pos hd ε h).2.2.2.1.le (P4R.scoreE_nonneg hd Q ε h p x b η a)
    · intro w hw hm η _ a θ
      have hc : ¬ FreeSite L.block.g x w := fun hfw => hf ⟨w,hw,hm,hfw⟩
      rw [ext_zero,add_zero,zero_add]
      exact zero_paid hd Q ε h p x w η a hx hw h₃
        (square_of_closed hd Q ε h p x w η a hc) (fun hfw => (hc hfw).elim) u hu z hz v θ

open TimeCX in
theorem p3aDSt_of_split (htime : SignedSites) (hrest : SignedTable)
    (hn : TerminalPrice) : P3aDSt :=
  p3aDSt_proof_cx htime (sparseTable_of_split hrest hn)

end CritFPTAS.CA1V2J.P16.P16K2Skeptic
end
