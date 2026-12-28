import CritFPTAS.CA1V2I
import CritFPTAS.IntegT14I15
import CritFPTAS.CA1V2_P16_alt_agyR2_Demand
import CritFPTAS.CA1V2_P16K_P3a_cx_Majorant
import CritFPTAS.CA1V2_P16K_P2_cx
import CritFPTAS.CA1V2_P16K_P3
import CritFPTAS.CA1V2_P16K_P4
import CritFPTAS.CA1V2_P16_alt_agy_OptCount

/-!
# P16K, P3a. The optional exponent and its predictable part

Sources: combination.md:54–87, placement.md:17–45, words.md:136–140.
The first-order term stays signed even on components with matrix rows.
An absolute comparison gas at the installed radii controls higher orders.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open Classical

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace P3acx
open altAgy altAgy.DartHardCore altOpusPI

section Concrete
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

local notation "L₀" => (plan hd Q ε h)
local notation "Z₀" => (Fibre.optional hd Q ε h p x w η a u z v θ)
local notation "G₀" => (cutOptGas hd Q ε h p x w η a u z v θ)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "W₀" => (cutOptW hd Q ε h p x w η a u z v θ)
local notation "δ₀" => (δK hd ε h)

/-- At a fixed word, the cluster error is at most a half dart square
and the B20 constant times the time square. -/
theorem optional_le (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (ha : ∀ E, Connected.cost Z₀ (optAvoid hd Q ε h p x w η a u z v θ E) δ₀ ≤ 2 ^ E.card) :
    Connected.exponent Z₀ δ₀ ≤ (∑ γ : Γ, W₀ γ).re +
      (∑ q, dLoad G₀ δ₀ q ^ 2) / 2 + SCCube.b20C δ₀ * ∑ i, tLoad G₀ δ₀ i ^ 2 := by
  have hz : Z₀ = (G₀).Z :=
    funext (cut_optional_eq_mkDartGas hd Q ε h p x w η a u z v θ hx hw)
  have havoid : Avoid G₀ δ₀ := by
    intro B
    have hb : optAvoid hd Q ε h p x w η a u z v θ B = (G₀).Zavoid B :=
      funext (optAvoid_eq_Zavoid hd Q ε h p x w η a u z v θ hx hw B)
    rw [← hz, ← hb]
    exact ha B
  rw [hz]
  exact exponent_le G₀ δ₀ (erase_mk _ _ _ _ _) havoid (δK_pos hd ε h)

/-- A usable time site has distance greater than g to every permanent. -/
def FreeSite (g : ℕ) (x : Instc d) (w : Word d x.t) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ i ≤ x.t ∧
    ∀ j ∈ permanents x.P w, j + g < i ∨ i + g < j

lemma free_of_component (γ : Γ) : FreeSite (L₀).block.g x w := by
  have hv : D4.valid L₀ x w γ.1.1.2 :=
    (((P21.Occurrence.placed_mem L₀ p x w).mp γ.1.2).2.resolve_left γ.2.2.1).2
  obtain ⟨I, hi⟩ := List.exists_mem_of_ne_nil _ γ.2.2.1
  obtain ⟨hwf, ho⟩ := hv.1 I hi
  have hn : I.recd.base.tkind ≠ .wall := by rw [(γ.2.1 I hi).1]; decide
  have hg : 1 ≤ (L₀).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  have hf : 1 ≤ I.recd.base.first := hwf.2.1.resolve_right hn
  have hl : I.recd.base.first ≤ I.recd.base.last := hwf.2.2.1
  have ht : I.recd.base.last ≤ x.t := hwf.last_le hg
  have hp := ho.2
  rw [if_neg hn] at hp
  have sep (j : ℕ) (hj : j ∈ permanents x.P w) :=
    W2.gap_of_pad_disjoint (g := (L₀).block.g) (f₁ := j) (l₁ := j) hg le_rfl hl hf
      (Disjoint.mono_left (show padIv (L₀).block.g j j ⊆ obsOf (L₀).block.g (permanents x.P w)
        from subset_biUnion_of_mem (fun j => padIv (L₀).block.g j j) hj) hp.symm)
  refine ⟨I.recd.base.first, hf, hl.trans ht, fun j hj => ?_⟩
  have := sep j hj
  omega

lemma room_of_free {g : ℕ} (hf : FreeSite g x w) : 2 * (g + 1) ≤ x.t := by
  obtain ⟨i, _, _, sep⟩ := hf
  have h0 := sep 0 (by simp [permanents, piBare, permBare, PermOf])
  have h1 := sep x.t (by simp [permanents, piBare, permBare, PermOf])
  omega

lemma horizon (γ : Γ) : 2 * ((L₀).block.g + 1) ≤ x.t :=
  room_of_free x w (free_of_component hd Q ε h p x w γ)

/-- A word with dense permanent sites needs no optional payment even at
the installed radius, however long its horizon. -/
theorem dense_exponent (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (ht : ¬ FreeSite (L₀).block.g x w) : Connected.exponent Z₀ δ₀ ≤ 0 := by
  have hem : (univ : Finset Γ) = ∅ :=
    eq_empty_of_forall_notMem fun γ _ => (ht (free_of_component hd Q ε h p x w γ)).elim
  have hle := cut_optional_exponent_le hd Q ε h p x w η a u z v θ hx hw
    (δK_pos hd ε h) (le_refl (0 : ℝ)) (fun _ => by rw [hem]; simp)
  simpa [hem] using hle

/-- All optional components disappear before the first possible internal interval. -/
theorem short_exponent (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (ht : x.t < 2 * ((L₀).block.g + 1)) :
    Connected.exponent Z₀ δ₀ ≤ 0 :=
  dense_exponent hd Q ε h p x w η a u z v θ hx hw (fun hf => ht.not_ge (room_of_free x w hf))

end Concrete

/-! ## A single input on every word -/

section Policies
variable {d t : ℕ}

lemma linear_add (r s : Policy d) (w : Word d t) :
    linear (r + s) w = linear r w + linear s w := by
  simp only [linear_eq_sum_slotMul, Pi.add_apply, mul_add, sum_add_distrib, Complex.add_re]

lemma variation_add_le (r s : Policy d) (w : Word d t) :
    variation (r + s) w ≤ 2 * variation r w + 2 * variation s w := by
  unfold variation
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  let l := (wordToList w).take j
  have h : (∑ i, ‖(r + s) l i‖) ≤ (∑ i, ‖r l i‖) + ∑ i, ‖s l i‖ := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => norm_add_le _ _
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  nlinarith only [sq_nonneg ((∑ i, ‖r l i‖) - ∑ i, ‖s l i‖)]

lemma linear_null (w : Word d t) : linear 0 w = 0 := by
  simp [linear_eq_sum_slotMul]

end Policies

section Predictor
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "r₀" => (rPred hd Q ε h p x)
local notation "f₀" => (euStatic hd Q ε h p x)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "E₀" => (scoreE hd Q ε h p x)
local notation "q₀" => (Score.view hd Q ε h p x)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "R₀" => (Input hd Q ε h p x)

/-- A zero policy works when every admissible word is blocked. -/
theorem dense_p3a (hx : OK (L₀).K ε p x) (ht : ∀ w : Word d x.t,
    x.P.live w → maskBare x.P x.n x.T w ≠ 0 → ¬FreeSite (L₀).block.g x w)
    (u : U3) (z v : ℂ) :
    ∃ r : R₀, ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ η : H₀, η.1 ∈ indepSets x.P.G x.P.S → ∀ (a : A₀) (θ : Fin x.t → Fin m),
      Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) (δK hd ε h) ≤
        linear (play hd Q ε h p x f₀ r (q₀ η) a u z v) w + (τ₀).χ * E₀ w η a / 4 := by
  refine ⟨0, fun w hw hm η _ a θ => ?_⟩
  have hr : play hd Q ε h p x f₀ 0 (q₀ η) a u z v = 0 := by
    funext l
    simp [play, Predict.guard]
  rw [hr, linear_null, zero_add]
  exact (dense_exponent hd Q ε h p x w η a u z v θ hx hw (ht w hw hm)).trans
    (div_nonneg (mul_nonneg (D0.tolerance_pos hd ε h).1.le
      (P4R.scoreE_nonneg hd Q ε h p x w η a)) (by norm_num))

/-- The frozen conclusion for every horizon too short for a free part. -/
theorem short_p3a (hx : OK (L₀).K ε p x) (ht : x.t < 2 * ((L₀).block.g + 1))
    (u : U3) (z v : ℂ) :
    ∃ r : R₀, ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ η : H₀, η.1 ∈ indepSets x.P.G x.P.S → ∀ (a : A₀) (θ : Fin x.t → Fin m),
      Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) (δK hd ε h) ≤
        linear (play hd Q ε h p x f₀ r (q₀ η) a u z v) w + (τ₀).χ * E₀ w η a / 4 :=
  dense_p3a hd Q ε h p x hx (fun w _ _ hf => ht.not_ge (room_of_free x w hf)) u z v

/-- A supplementary policy can be restricted to the short trajectories
and the components with multiple parts. Scalar forecasts use the known
issuing-time policy. -/
lemma play_add (s : R₀) (η : H₀) (a : A₀) (u : U3) (z v : ℂ)
    (hr : ∀ b, Good x b → variation (r₀ (q₀ η) a u z v) b ≤ (τ₀).ξ * E₀ b η a / 4)
    (hs : ∀ b, Good x b → variation (s (q₀ η) a u z v) b ≤ (τ₀).ξ * E₀ b η a / 4)
    (w : Word d x.t) (hw : Good x w) :
    linear (play hd Q ε h p x f₀ (r₀ + s) (q₀ η) a u z v) w =
      linear (r₀ (q₀ η) a u z v) w + linear (s (q₀ η) a u z v) w := by
  refine (P3.linear_play_eq hd Q ε h p x f₀ (r₀ + s) (q₀ η) a u z v ?_ w hw).trans
    (linear_add _ _ w)
  intro b hb
  change variation (r₀ (q₀ η) a u z v + s (q₀ η) a u z v) b ≤ (τ₀).ξ * E₀ b η a
  refine (variation_add_le _ _ b).trans ?_
  linarith only [hr b hb, hs b hb]

end Predictor

/-! ## A common square estimate for issuing slots and permanent collisions

Charge a free placement at its terminal and at every site which would forbid
it if made permanent. Take the union of these events. -/

section Scalar
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "Y" => (P21.Path.Index d x.t × Part d x.t)
local notation "s₀" => (emptyPredPlaced hd Q ε h p x w)
local notation "E₀" => (scoreE hd Q ε h p x w)
local notation "τ₀" => (D0.tolerance hd ε h)

def issueSet (j : ℕ) : Finset Y :=
  (s₀).filter (fun b => b.2.recd.base.tmark = j ∨
    ¬ D4.obstacles (L₀).block {j} b.2.recd)

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z : ℂ)
local notation "r₀" => (rPred hd Q ε h p x (Score.view hd Q ε h p x η))
local notation "b₀" => (rawExactNoMul hd Q ε h p x w η a u z)
local notation "J₀" => (issueSet hd Q ε h p x w)

def issueLoad (j : ℕ) : ℝ := ∑ b ∈ J₀ j, ‖b₀ b.2‖
local notation "q₁" => (issueLoad hd Q ε h p x w η a u z)

lemma issueLoad_nn (j : ℕ) : 0 ≤ q₁ j :=
  sum_nonneg fun _ _ => norm_nonneg _

/-- Pointwise slot majorant on the full word. The history in the definition
of the predictor can be eliminated within a single fibre of the terminal. -/
lemma slot_le (hr : 1 ≤ p.R) (v : ℂ) {j : ℕ} (hj : j < x.t) :
    (∑ i : Fin d, ‖r₀ a u z v ((wordToList w).take j) i‖) ≤ q₁ j := by
  let l := (wordToList w).take j
  have hl : l.length = j := by simp [l, wordToList_length, min_eq_left hj.le]
  let w' := Predict.history hd x.t (l.map rawSlot)
  let η' := Predict.reference hd Q ε h p x (Score.view hd Q ε h p x η)
  have hsl : ∀ k : Fin x.t, k.val < j →
      AH.N.RD8S.slotL (letterAt w' k) = AH.N.RD8S.slotL (letterAt w k) :=
    fun k hk => history_slotL_eq hd w j hj.le k hk
  let f : Y → Fin d := fun b => b.2.recd.base.tslot
  have hf := Finset.sum_fiberwise_of_maps_to (s := J₀ j) (t := univ) (g := f)
    (f := fun b => ‖b₀ b.2‖) (fun _ _ => mem_univ _)
  unfold issueLoad
  rw [← hf]
  refine sum_le_sum fun i _ => ?_
  let s := (emptyPredPlaced hd Q ε h p x w').filter (fun b =>
    b.2.recd.base.tmark = l.length ∧ b.2.recd.base.tslot = i)
  have hs : s ⊆ (J₀ j).filter (fun b => f b = i) := by
    intro b hb
    obtain ⟨hb', ht, hi⟩ := mem_filter.mp hb
    have ht' := ht.trans hl
    have hb'' := (emptyPredPlaced_prefix_iff hd Q ε h p x hr b
      (w := w') (w' := w) (fun k hk => hsl k (ht' ▸ hk))).mp hb'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb'', Or.inl ht'⟩, hi⟩
  change ‖∑ b ∈ s, rawExactNoMul hd Q ε h p x w' η' a u z b.2‖ ≤ _
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_)
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)))
  refine sum_congr rfl fun b hb => congrArg norm ?_
  obtain ⟨hmem, ht, _⟩ := mem_filter.mp hb
  obtain ⟨hiso, hpred, hdec, _⟩ := mem_filter.mp hmem
  obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem L₀ p x).mp (List.mem_toFinset.mp hiso)
  exact rawExactNoMul_congr hd Q ε h p x hr a u z hidx hsp hdec hpred
    (fun k hk => hsl k (by rw [← hl, ← ht]; exact hk)) (observed_reference_view hd Q ε h p x η)

theorem variation_le_issues (hr : 1 ≤ p.R) (v : ℂ) :
    variation (r₀ a u z v) w ≤ ∑ j ∈ range (x.t + 1), q₁ j ^ 2 := by
  unfold variation
  rw [sum_range_succ]
  refine le_add_of_le_of_nonneg (sum_le_sum fun j hj => ?_) (sq_nonneg _)
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _)
    (slot_le hd Q ε h p x w η a u z hr v (mem_range.mp hj)) 2

/-- A site witnessing an obstacle suffices by itself, including when
the failed test concerns a forbidden mark instead of an interval. -/
lemma hit {b : Y} (hb : b ∈ s₀)
    (ho : ¬ D4.obstacles (L₀).block (permanents x.P w) b.2.recd) :
    ∃ j ∈ permBare x.P w, b ∈ J₀ j := by
  have hn : b.2.recd.base.tkind ≠ .wall := by
    rw [(mem_filter.mp hb).2.1.1.1]
    decide
  by_contra! hnone
  have hs (j : ℕ) (hj : j ∈ permBare x.P w) :
      D4.obstacles (L₀).block {j} b.2.recd := by
    by_contra hbad
    exact hnone j hj (mem_filter.mpr ⟨hb, Or.inr hbad⟩)
  apply ho
  unfold D4.obstacles
  rw [if_neg hn]
  constructor
  · exact disjoint_left.mpr fun {j} hj hj' =>
      disjoint_left.mp (hs j hj').1 hj (mem_singleton_self _)
  · refine disjoint_left.mpr fun {i} hi hi' => ?_
    obtain ⟨j, hj, hp⟩ := mem_biUnion.mp hi'
    have hh := (hs j hj).2
    rw [if_neg hn] at hh
    exact disjoint_left.mp hh hi (mem_biUnion.mpr ⟨j, mem_singleton_self _, hp⟩)

include hd in
lemma slotMul_le (i j : Fin d) : ‖SCB25.slotMul d i j‖ ≤ d := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold SCB25.slotMul
  by_cases hij : i = j
  · rw [if_pos hij, mul_one, show (1 : ℂ) - d = ((1 - (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  · rw [if_neg hij, mul_zero, sub_zero, norm_one]
    linarith

/-- Charge each excluded term to a permanent witness. No injectivity
of the assignment from terms to witnesses is required. -/
theorem collision_le (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (v : ℂ) (θ : Fin x.t → Fin m) :
    (∑ γ ∈ predOptComps hd Q ε h p x w, cutOptW hd Q ε h p x w η a u z v θ γ).re -
      linear (r₀ a u z v) w ≤ (d : ℝ) * ∑ j ∈ permBare x.P w, q₁ j := by
  rw [predOptComps_sub_linear_rPred hd Q ε h p x w hx hw η a u z v θ]
  let s := (s₀).filter (fun b => ¬ D4.obstacles (L₀).block (permanents x.P w) b.2.recd)
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
  have hprice : ∀ b ∈ s, ‖rawExact hd Q ε h p x w η a u z v θ [b.2]‖ ≤
      (d : ℝ) * ‖b₀ b.2‖ := by
    intro b hb
    have hmem := (mem_filter.mp hb).1
    obtain ⟨hiso, hpred, hdec, _⟩ := mem_filter.mp hmem
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem L₀ p x).mp (List.mem_toFinset.mp hiso)
    have ht := emptyPredPlaced_tmark_lt hd Q ε h p x hx.1 w hmem
    rw [rawExact_eq_slotMul_mul_noMul hd Q ε h p x hx.1 w η a u z v θ hidx hsp hdec hpred ht,
      norm_mul]
    exact mul_le_mul_of_nonneg_right (slotMul_le hd _ _) (norm_nonneg _)
  refine (sum_le_sum hprice).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcover : s ⊆ (permBare x.P w).biUnion J₀ := by
    intro b hb
    exact mem_biUnion.mpr (hit hd Q ε h p x w (mem_filter.mp hb).1 (mem_filter.mp hb).2)
  refine (sum_le_sum_of_subset_of_nonneg hcover (fun b _ _ => norm_nonneg (b₀ b.2))).trans ?_
  exact I14.sum_biUnion_le_of_nonneg _ J₀ (fun b => ‖b₀ b.2‖) (fun _ => norm_nonneg _)

def issueRate : ℝ :=
  min ((τ₀).ξ / 4) (((τ₀).χ / 16) ^ 2 / ((d : ℝ) ^ 2 * cPiB25 d))

lemma issueRate_pos : 0 < issueRate hd ε h := by
  have ha := (D0.tolerance_pos hd ε h).1
  have hb := (D0.tolerance_pos hd ε h).2.2.2.1
  have hc := altAgyR2.cPiB25_pos d
  have hd' : 0 < d := by omega
  unfold issueRate
  positivity

/-- Cauchy–Schwarz converts the collision charge into a first-power
payment using the permanent count from the bare path. -/
theorem scalar_paid (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (v : ℂ) (θ : Fin x.t → Fin m)
    (hload : ∑ j ∈ range (x.t + 1), q₁ j ^ 2 ≤ issueRate hd ε h * E₀ η a) :
    (∑ γ ∈ predOptComps hd Q ε h p x w, cutOptW hd Q ε h p x w η a u z v θ γ).re ≤
      linear (r₀ a u z v) w + (τ₀).χ * E₀ η a / 16 := by
  have hE := P4R.scoreE_nonneg hd Q ε h p x w η a
  have hπ : ((permBare x.P w).card : ℝ) ≤ cPiB25 d * E₀ η a :=
    (target_pi_count_rObs (by omega : 1 ≤ d) x.P w (x.P.sdl_bareLive_of_live w hw)).2.2 _
      (scoreB26_ge _ _ _ _ (fun b _ _ a => euStatic_nonneg hd Q ε h p x b a _)
        (obstacle_ge hd ε) w η a)
  have hs : permBare x.P w ⊆ range (x.t + 1) :=
    fun j hj => mem_range.mpr (Nat.lt_succ_of_le (CritFPTAS.CA1V2J.P3.perm_bound x w j hj))
  have hs' : ∑ j ∈ permBare x.P w, q₁ j ^ 2 ≤ issueRate hd ε h * E₀ η a :=
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _).trans hload
  have hd' : 0 < d := by omega
  have hc := altAgyR2.cPiB25_pos d
  have hb : issueRate hd ε h * ((d : ℝ) ^ 2 * cPiB25 d) ≤ ((τ₀).χ / 16) ^ 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hp := (D0.tolerance_pos hd ε h).1
  rw [add_comm, ← sub_le_iff_le_add]
  refine (collision_le hd Q ε h p x w η a u z hx hw v θ).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  calc
    _ ≤ (d : ℝ) ^ 2 * ((cPiB25 d * E₀ η a) * (issueRate hd ε h * E₀ η a)) := by
      refine mul_le_mul_of_nonneg_left ((sq_sum_le_card_mul_sum_sq (s := permBare x.P w) (f := q₁)).trans ?_) (sq_nonneg _)
      exact mul_le_mul hπ hs' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (issueRate hd ε h * ((d : ℝ) ^ 2 * cPiB25 d)) * E₀ η a ^ 2 := by ring
    _ ≤ ((τ₀).χ / 16) ^ 2 * E₀ η a ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = _ := by ring

end Scalar


/-! ## Forecasting the short rows

State the remaining signed estimate with coefficients indexed by the
issuing time and the whole word. They need only agree on equal slot
prefixes. In particular the word used to evaluate a prefix can have a
failing continuation. -/

section Slots
variable {d t : ℕ}
abbrev Offers (d t : ℕ) := Word d t → ℕ → Fin d → ℂ

def AtArrival (f : Offers d t) : Prop :=
  ∀ w b : Word d t, ∀ j < t,
    (∀ k : Fin t, k.val < j →
      AH.N.RD8S.slotL (letterAt w k) = AH.N.RD8S.slotL (letterAt b k)) →
        f w j = f b j

def forecast (hd : 2 ≤ d) (f : Offers d t) : Policy d :=
  fun l => f (Predict.history hd t (l.map rawSlot)) l.length

def signedOffers (f : Offers d t) (w : Word d t) : ℝ :=
  ∑ j : Fin t, (∑ i, SCB25.slotMul d (rawSlot (letterAt w j)) i * f w j.val i).re

variable (hd : 2 ≤ d) (f : Offers d t) (hf : AtArrival f) (w : Word d t)
include hf

theorem forecast_take {j : ℕ} (hj : j < t) :
    forecast hd f ((wordToList w).take j) = f w j := by
  unfold forecast
  rw [List.length_take, wordToList_length, min_eq_left hj.le]
  exact hf _ w j hj (fun k hk => history_slotL_eq hd w j hj.le k hk)

theorem forecast_linear : linear (forecast hd f) w = signedOffers f w := by
  rw [linear_eq_sum_slotMul]
  exact sum_congr rfl fun j _ => by rw [forecast_take hd f hf w j.isLt]

theorem forecast_variation :
    variation (forecast hd f) w = ∑ j ∈ range t, (∑ i, ‖f w j i‖) ^ 2 := by
  exact sum_congr rfl fun j hj => by rw [forecast_take hd f hf w (mem_range.mp hj)]

end Slots

/-! ## Remaining local estimates on long words -/

structure Long {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (u : U3) (z v : ℂ) : Prop where
  ok : OK (plan hd Q ε h).K ε p x
  room : 2 * ((plan hd Q ε h).block.g + 1) ≤ x.t
  size : x.t < x.P.S.card
  exists_live : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0
  unz : u ≠ 0
  hu : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu
  znz : z ≠ 0
  hz : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν
  hv : v ∈ InterpLog.tube (plan hd Q ε h).K.rv

section Targets

/-- Single scalar majorant, for both the variance test and the missing
permanent terms. It is evaluated before choosing the actual terminal slot. -/
def ScalarSquare : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (u : U3) (z v : ℂ), Long hd Q ε h p x u z v →
  ∀ w : Word d x.t, Good x w →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    ∑ j ∈ range (x.t + 1), issueLoad hd Q ε h p x w η a u z j ^ 2 ≤
      issueRate hd ε h * scoreE hd Q ε h p x w η a

/-- The contribution from pairs sharing a matrix output dart. -/
def DartSquare : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (u : U3) (z v : ℂ), Long hd Q ε h p x u z v →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    (∑ q, dLoad (cutOptGas hd Q ε h p x w η a u z v θ) (δK hd ε h) q ^ 2) / 2 ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 32

/-- The B20 payment for pairs meeting at a time site. -/
def TimeSquare : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (u : U3) (z v : ℂ), Long hd Q ε h p x u z v →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    SCCube.b20C (δK hd ε h) *
      (∑ i, tLoad (cutOptGas hd Q ε h p x w η a u z v θ) (δK hd ε h) i ^ 2) ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 32

/-- The first-power N16 correction on the terminal. -/
def TerminalError : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (u : U3) (z v : ℂ), Long hd Q ε h p x u z v →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    ∑ γ ∈ n16EOptComps hd Q ε h p x w, ‖cutOptW hd Q ε h p x w η a u z v θ γ‖ ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 32

/-- The U4 errors on preceding links. -/
def LinkError : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (u : U3) (z v : ℂ), Long hd Q ε h p x u z v →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    ∑ γ ∈ u4EOptComps hd Q ε h p x w, ‖cutOptW hd Q ε h p x w η a u z v θ γ‖ ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 32

/-- The last-issuance estimate, confined to the fourth bucket. One
family of slot coefficients must serve all orders and hidden samples
producing the same view. -/
def ShortOffers : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (u : U3) (z v : ℂ), Long hd Q ε h p x u z v →
  ∃ f : Score.View hd Q ε h p x → D7.Cover (plan hd Q ε h) p x → Offers d x.t,
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
    let F := f (Score.view hd Q ε h p x η) a
    AtArrival F ∧
    (∀ b : Word d x.t, Good x b →
      ∑ j ∈ range x.t, (∑ i, ‖F b j i‖) ^ 2 ≤
        (D0.tolerance hd ε h).ξ * scoreE hd Q ε h p x b η a / 4) ∧
    ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ θ : Fin x.t → Fin m,
      (∑ γ ∈ shortOrMultiOptComps hd Q ε h p x w, cutOptW hd Q ε h p x w η a u z v θ γ).re ≤
        signedOffers F w + (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 16

end Targets


/-- An absolute criterion useful near zero. Only the cardinalities of
the two site sets appear in the loss. -/
def massLoss (ι D : Type) [Fintype ι] [Fintype D] (δ : ℝ) : ℝ :=
  1 + (Fintype.card D : ℝ) / 2 + SCCube.b20C δ * Fintype.card ι

lemma b20_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ SCCube.b20C δ := by
  unfold SCCube.b20C
  have : 0 < min (1 / 8 : ℝ) (δ / 4) := lt_min (by norm_num) (by positivity)
  positivity

theorem exponent_le_mass {ι D Ω : Type} [Fintype ι] [Fintype D]
    [DecidableEq ι] [DecidableEq D] (G : DartGas ι D Ω) (δ : ℝ)
    (he : Erase G) (hδ : 0 < δ) {r : ℝ} (hr : r ≤ 1)
    (hM : ∑ γ ∈ G.P, price G δ γ ≤ r) :
    Connected.exponent G.Z δ ≤ massLoss ι D δ * r := by
  have hf (p : Ω → Prop) [DecidablePred p] :
      ∑ γ ∈ G.P.filter p, price G δ γ ≤ r :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun γ _ _ => price_nn G δ γ).trans hM
  have hq (q : D) : dLoad G δ q ≤ r := hf _
  have ha : Avoid G δ := by
    intro B
    have hload : ∀ q : D,
        ∑ γ ∈ G.P.filter (fun γ => q ∈ G.Q γ),
          ‖G.w γ‖ * Real.exp (δ * ((G.F γ).card : ℝ)) * (1 + (1 : ℝ)) ^ (G.Q γ).card ≤ 1 := by
      intro q
      rw [one_add_one_eq_two]
      exact (hq q).trans hr
    simpa only [one_add_one_eq_two] using cost_Zavoid_le G zero_le_one hload B
  have hs : (∑ γ ∈ G.P, G.w γ).re ≤ r := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ((sum_le_sum ?_).trans hM))
    intro γ _
    exact (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp
      (mul_nonneg hδ.le (Nat.cast_nonneg _)))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  have hsq {α : Type} [Fintype α] (f : α → ℝ) (hn : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ r) :
      ∑ i, f i ^ 2 ≤ Fintype.card α * r := by
    have hi : ∀ i, f i ^ 2 ≤ r := fun i => (sq_le (hn i) ((hb i).trans hr)).trans (hb i)
    simpa using (sum_le_sum (s := univ) fun i _ => hi i)
  have hd := hsq (dLoad G δ) (dLoad_nn G δ) hq
  have ht := hsq (tLoad G δ) (fun _ => sum_nonneg fun γ _ => price_nn G δ γ) (fun _ => hf _)
  refine (exponent_le G δ he ha hδ).trans ?_
  unfold massLoss
  linarith only [hs, hd, mul_le_mul_of_nonneg_left ht (b20_nonneg hδ)]


/-! ## An unconditional inner radius for every finite instance

This estimate does not calibrate the installed tube. It proves that one
positive radius works simultaneously for all words, covers, orders and
hidden samples, with no restriction at all on the shortening parameter.
It also yields a sufficient total-activity test at individual points. -/

section Inner
open Filter Topology D7
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "θ₀" => (Fin x.t → Fin m)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "G₀" => (cutOptGas hd Q ε h p x w)
local notation "δ₀" => (δK hd ε h)

/-- Freezing just the three intrinsic variables, the cost marker and
the shortening parameter leaves a bounded function of the sample. -/
theorem raw_bounded (a : A₀) (θ : θ₀) (i : Fin (C₀).length) :
    P8.BM (fun η => Fibre.raw hd Q ε h p x w η a 1 1 0 θ i) := by
  have hb : P8.BM (fun η => core hd Q ε h p x η a 1 1 0 w i) := by
    apply direct_bm
    refine P8.BM.listProd _ (F := fun I y => ReplayScale.stripped L₀ p x w y I 1 1 0)
      fun I => ?_
    have hr : P8.BM (fun y => D9.replay L₀ p x w y false I) :=
      P8.BM.of_fintype (fun s => D9.replay L₀ p x w
        ((s, (P8.basePoint L₀ p x).1.2), (P8.basePoint L₀ p x).2) false I)
        (show Measurable (fun y : Ω L₀ p x => y.1.1) from measurable_fst.fst)
    unfold ReplayScale.stripped
    exact (P8.BM.const _).mul (((hr.mul (P8.cover L₀ p x w I)).mul
      (P8.bounded_emit L₀ p x w I)).mul (P8.BM.listProd _
        (F := fun q y => D8.row L₀ p x w y I.recd q 0) fun q =>
          P7.Regularity.row_bound p x w hd Q ε h I.recd q 0))
  exact hb.mul (P8.BM.const _)

/-- No active reader can occur in the optional part. -/
lemma optional_reader_free (γ : Γ) (η : H₀) :
    P7.activeReaders L₀ p x w γ.1.1.2 hd
      (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) = ∅ := by
  refine eq_empty_of_forall_notMem fun j hj => ?_
  have ha := (mem_filter.mp hj).2
  have he := List.get_mem (P7.ordered x γ.1.1.2) j
  have hm : ∀ e ∈ P7.ordered x γ.1.1.2, e.2.1.term ≠ .z4 := by
    intro e he'
    obtain ⟨I,hI,hq⟩ := List.mem_flatMap.mp he'
    obtain ⟨q,hqr,rfl⟩ := List.mem_map.mp hq
    exact (γ.2.1 I hI).2.2.2 q hqr
  exact hm _ he ha.2.1

lemma component_factor (γ : Γ) (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : θ₀) :
    cutOptW hd Q ε h p x w η a u z v θ γ =
      mon (D8.uGrade γ.1.1.2) u * z ^ D8.zGrade γ.1.1.2 *
        cutOptW hd Q ε h p x w η a 1 1 0 θ γ := by
  unfold cutOptW rawExact unitStoppedRows
  rw [optional_reader_free hd Q ε h p x w γ η]
  simp [mon, mul_assoc]

lemma mon_at_zero {k : A3} (hk : k ≠ 0) : mon k 0 = 0 := by
  by_cases h1 : k.1 = 0
  · by_cases h2 : k.2.1 = 0
    · have h3 : k.2.2 ≠ 0 := fun e => hk (Prod.ext h1 (Prod.ext h2 e))
      simp [mon, zero_pow h3]
    simp [mon, zero_pow h2]
  simp [mon, zero_pow h1]

/-- Each component tends uniformly to zero. The weight of the
unrestricted sample is controlled by boundedness of the scaled
private average, without a compactness assumption on sample space. -/
theorem small_component (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (a : A₀) (θ : θ₀) (γ : Γ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ u : U3 in 𝓝 0, ∀ (η : H₀) (z v : ℂ), ‖z‖ ≤ Real.exp (L₀).K.ν →
      price (G₀ η a u z v θ) δ₀ γ ≤ r := by
  have hc : γ.1.1.2 ∈ C₀ := by
    rw [← P21.Occurrence.placed_map L₀ p x w]
    exact List.mem_map.mpr ⟨_, γ.1.2, rfl⟩
  have hdeg := degree_ne_zero hd Q ε h p x hx hw hc γ.2.2.1
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
  obtain ⟨M, hM, hm⟩ := (raw_bounded hd Q ε h p x w a θ i).2
  let B := Real.exp (L₀).K.ν ^ D8.zGrade γ.1.1.2
  let R := Real.exp (δ₀ * ((cutOptF hd Q ε h p x w γ).card : ℝ))
  let T : ℝ := 2 ^ (cutOptQ hd Q ε h p x w γ).card
  let F := fun u : U3 => ‖mon (D8.uGrade γ.1.1.2) u‖ * B * M * R * T
  have hF : Continuous F := by unfold F mon; fun_prop
  have hz : F 0 < r := by simpa [F, mon_at_zero hdeg] using hr
  filter_upwards [hF.continuousAt.eventually (gt_mem_nhds hz)] with u hu
  intro η z v hz'
  have hb := hm η
  dsimp only at hb
  rw [raw_eq_rawExact hd Q ε h p x w η a 1 1 0 θ hx hw i, hi] at hb
  refine le_trans ?_ (le_of_lt (show F u < r from hu))
  change ‖cutOptW hd Q ε h p x w η a u z v θ γ‖ * R * T ≤ _
  rw [component_factor, norm_mul, norm_mul, norm_pow]
  have hR : 0 ≤ R := (Real.exp_pos _).le
  have hT : 0 ≤ T := by unfold T; positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' _)
      (norm_nonneg _)) hb (norm_nonneg _) (mul_nonneg (norm_nonneg _) (by positivity))) hR) hT


/-- A radius uniform in all the finite indices, and also uniform in
the continuous hidden variables and the numerical markers. -/
theorem inner_p3a (hx : OK (L₀).K ε p x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ (L₀).K.ρu ∧
    ∀ u : U3, (∀ j, ‖u j‖ ≤ ρ) →
    ∀ z : ℂ, ‖z‖ ≤ Real.exp (L₀).K.ν → ∀ v : ℂ,
    ∃ r : Input hd Q ε h p x,
    ∀ b : Word d x.t, x.P.live b →
    ∀ (η : H₀) (a : A₀) (θ : θ₀),
      Connected.exponent (Fibre.optional hd Q ε h p x b η a u z v θ) δ₀ ≤
        linear (play hd Q ε h p x (euStatic hd Q ε h p x) r
          (Score.view hd Q ε h p x η) a u z v) b +
            (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x b η a / 4 := by
  let C := massLoss (Fin (x.t+1)) (D8.Dart x) δ₀
  have hδ := δK_pos hd ε h
  have hχ := (D0.tolerance_pos hd ε h).1
  have hC : 0 < C := by
    have := b20_nonneg hδ
    unfold C massLoss
    positivity
  let r : ℝ := min 1 ((D0.tolerance hd ε h).χ / 4 / C)
  have hr : 0 < r := lt_min one_pos (div_pos (div_pos hχ (by norm_num)) hC)
  have hs : ∀ᶠ u : U3 in 𝓝 0, ∀ b : Word d x.t, x.P.live b →
      ∀ (a : A₀) (θ : θ₀) (η : H₀) (z v : ℂ), ‖z‖ ≤ Real.exp (L₀).K.ν →
        ∑ γ : CutOptComp hd Q ε h p x b, price (cutOptGas hd Q ε h p x b η a u z v θ) δ₀ γ ≤ r := by
    refine eventually_all.mpr fun b => ?_
    by_cases hb : x.P.live b
    · simp only [hb, true_implies]
      refine eventually_all.mpr fun a => eventually_all.mpr fun θ => ?_
      let N := Fintype.card (CutOptComp hd Q ε h p x b)
      let c : ℝ := r / ((N : ℝ) + 1)
      have hc : 0 < c := by unfold c; positivity
      have hall := eventually_all.mpr (fun γ => small_component hd Q ε h p x b hx hb a θ γ hc)
      filter_upwards [hall] with u hu
      intro η z v hz
      refine (sum_le_sum (s := univ) fun γ _ => hu γ η z v hz).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
      change (N : ℝ) * c ≤ r
      refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hc.le).trans ?_
      exact (mul_div_cancel₀ r (show (N : ℝ) + 1 ≠ 0 by positivity)).le
    · exact Eventually.of_forall fun _ h' => (hb h').elim
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨min (R / 2) (L₀).K.ρu, lt_min (half_pos hR) (D0.tube_pos hd ε h),
    min_le_right _ _, fun u hu z hz v => ⟨0, fun b hb η a θ => ?_⟩⟩
  have hmem : u ∈ Metric.ball (0 : U3) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact ((pi_norm_le_iff_of_nonneg (half_pos hR).le).mpr
      (fun j => (hu j).trans (min_le_left _ _))).trans_lt (half_lt_self hR)
  have hsize := hsub hmem b hb a θ η z v hz
  let G := cutOptGas hd Q ε h p x b η a u z v θ
  have he : Fibre.optional hd Q ε h p x b η a u z v θ = G.Z :=
    funext (cut_optional_eq_mkDartGas hd Q ε h p x b η a u z v θ hx hb)
  have hp : play hd Q ε h p x (euStatic hd Q ε h p x) 0
      (Score.view hd Q ε h p x η) a u z v = 0 := by
    funext l
    simp [play, Predict.guard]
  rw [hp, linear_null, zero_add, he]
  refine (exponent_le_mass G δ₀ (erase_mk _ _ _ _ _) hδ
    (show r ≤ 1 from min_le_left _ _) hsize).trans ?_
  have he1 : 1 ≤ scoreE hd Q ε h p x b η a :=
    scoreB26_ge_one _ _ _ _ (fun b _ _ a => euStatic_nonneg hd Q ε h p x b a _)
      (obstacle_ge hd ε) b η a
  have hcr : C * r ≤ (D0.tolerance hd ε h).χ / 4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  exact hcr.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right hχ.le he1) (by norm_num))

end Inner


/-! ## Quadratic exclusion cost without P2 -/

section Squares
variable {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D] [DecidableEq Ω]
  (P : Finset Ω) (F : Ω → Finset ι) (hf : ∀ γ ∈ P, (F γ).Nonempty)
  (Q : Ω → Finset D) (r : Ω → ℝ) (δ : ℝ)
local notation "N₀" => (negGas P F hf Q r)
local notation "C₀" => (charge P F hf Q r δ)
local notation "p₀" => (base F r δ)

def dart (q : D) : ℝ :=
  ∑ γ ∈ P.filter (fun γ => q ∈ Q γ), p₀ γ * C₀ (Q γ)

lemma dart_nn (hr : ∀ γ ∈ P, 0 ≤ r γ) (q : D) : 0 ≤ dart P F hf Q r δ q :=
  sum_nonneg fun γ hγ => mul_nonneg
    (mul_nonneg (hr γ (mem_filter.mp hγ).1) (Real.exp_pos _).le)
    (zero_le_one.trans (charge_ge_one P F hf Q r δ (Q γ)))

lemma one_dart (hr : ∀ γ ∈ P, 0 ≤ r γ) (q : D) :
    C₀ {q} - 1 ≤ dart P F hf Q r δ q := by
  have form : altCore.CondForm (P.filter fun γ => q ∈ Q γ)
      F (fun γ => -(r γ : ℂ)) (fun γ => (N₀).Zavoid (Q γ))
      (fun S => (N₀).Z S - (N₀).Zavoid {q} S) := by
    intro S
    dsimp only
    rw [(N₀).peel _ q (mem_singleton_self q), erase_singleton, (N₀).hZavoid_empty, sub_sub_cancel]
    change (∑ γ ∈ P.filter (fun γ => q ∈ Q γ ∧ Disjoint (Q γ) ∅ ∧ F γ ⊆ S),
      -(r γ : ℂ) * (N₀).Zavoid (∅ ∪ Q γ) (S \ F γ)) = _
    simp [filter_filter]
  unfold charge
  rw [← diff_cost_eq δ N₀ {q} (mkDartGas_Zavoid_empty P F hf Q (fun γ => -(r γ : ℂ)) {q})]
  refine (cost_le_condCost (N₀).hZ form δ).trans (sum_le_sum fun γ hγ => ?_)
  simp only [norm_neg, Complex.norm_real, Real.norm_of_nonneg (hr γ (mem_filter.mp hγ).1)]
  exact le_rfl

/-- Relative excess of a removal is subadditive in its darts. -/
lemma charge_sub_one (hr : ∀ γ ∈ P, 0 ≤ r γ) (B : Finset D) :
    C₀ B - 1 ≤ C₀ B * ∑ q ∈ B, dart P F hf Q r δ q := by
  induction B using Finset.induction_on with
  | empty => rw [charge_empty, sub_self, sum_empty, mul_zero]
  | @insert q B hq ih =>
    have hb := charge_ge_one P F hf Q r δ B
    have hc := charge_ge_one P F hf Q r δ (insert q B)
    have hu : C₀ (insert q B) ≤ C₀ {q} * C₀ B := by
      simpa only [singleton_union] using charge_union P F hf Q r δ hr {q} B
    have hp := dart_nn P F hf Q r δ hr q
    rw [sum_insert hq]
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hb)
    linarith only [hu, mul_le_mul_of_nonneg_right (one_dart P F hf Q r δ hr q) (zero_le_one.trans hb),
      mul_le_mul_of_nonneg_left ih (zero_le_one.trans hc),
      mul_le_mul_of_nonneg_right hc (mul_nonneg hp (zero_le_one.trans hb))]

theorem excess_le_squares [Fintype D] (hr : ∀ γ ∈ P, 0 ≤ r γ) :
    excess P F hf Q r δ ≤ ∑ q, dart P F hf Q r δ q ^ 2 := by
  let f := dart P F hf Q r δ
  calc
    _ ≤ ∑ γ ∈ P, p₀ γ * C₀ (Q γ) * ∑ q ∈ Q γ, f q := by
      refine sum_le_sum fun γ hγ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (charge_sub_one P F hf Q r δ hr (Q γ))
        (mul_nonneg (hr γ hγ) (Real.exp_pos _).le)
    _ = ∑ γ ∈ P, ∑ q : D, if q ∈ Q γ then p₀ γ * C₀ (Q γ) * f q else 0 := by
      refine sum_congr rfl fun γ _ => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, univ_inter, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul, sq]
      rfl

end Squares

end P3acx
end CritFPTAS.CA1V2J.P16.P16K
