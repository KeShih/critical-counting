import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K_v2_cx_Loads

/-!
# Last issuance and permanent deletions

The table is indexed by the issuing time, prescribed slot and the
individual alternatives of the unrestricted expansion. A coefficient
is evaluated on the slot history *before* that time. In particular
neither the current choice nor the padded right boundary is visible.

One incidence estimate suffices for both the slot variation and the
terms lost on deletion. This argument uses the count of permanent
positions from the bare word and permits arbitrary overlaps among the
lost alternatives. See combination.md §§2.1 and 2.2.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.V2CX
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16
open Classical altAgy altAgy.W2 P3acx
set_option maxHeartbeats 690000
set_option maxRecDepth 4096
set_option autoImplicit false

namespace Issue
variable {d t : ℕ} {α : Type} [Fintype α]
variable (time : α → Fin t) (slot : α → Fin d) (val : α → List (Fin d) → ℂ)

def coeff (w : Word d t) (b : α) : ℂ :=
  val b (((wordToList w).take (time b).val).map rawSlot)

def term (w : Word d t) (b : α) : ℂ :=
  slotMul d (rawSlot (letterAt w (time b))) (slot b) * coeff time val w b

def policy : Policy d := fun l s =>
  ∑ b ∈ (univ.filter (fun b => (time b).val = l.length)).filter (fun b => slot b = s),
     val b (l.map rawSlot)

variable (w : Word d t)
local notation "V" => (coeff time val w)
local notation "B" => (term time slot val w)
local notation "R" => (policy time slot val)

theorem branch (j : Fin t) (s : Fin d) :
    R ((wordToList w).take j.val) s =
      ∑ b ∈ (univ.filter (fun b => time b = j)).filter (fun b => slot b = s), V b := by
  unfold policy
  rw [List.length_take, wordToList_length, min_eq_left j.isLt.le]
  simp only [Fin.val_eq_val]
  refine sum_congr rfl fun b hb => ?_
  unfold coeff
  rw [(mem_filter.mp (mem_filter.mp hb).1).2]

theorem total :
    linear R w = (∑ b, B b).re := by
  rw [linear_eq_sum_slotMul, ← sum_fiberwise univ time, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_fiberwise _ slot]
  apply congrArg Complex.re
  refine sum_congr rfl fun s _ => ?_
  rw [branch, Finset.mul_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hb,hs⟩ := mem_filter.mp hb
  unfold term
  rw [hs, (mem_filter.mp hb).2]

variable (hit : α → Finset ℕ)

def incident (i : ℕ) := univ.filter fun b => (time b).val = i ∨ i ∈ hit b

def load (i : ℕ) : ℝ := ∑ b ∈ incident time hit i, ‖V b‖

local notation "M" => (load time val w hit)

theorem variation_le :
    variation R w ≤ ∑ i ∈ range (t+1), M i ^ 2 := by
  refine le_trans (b := ∑ i ∈ range t, M i ^ 2) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _))
      (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun i hi => pow_le_pow_left₀ (by positivity) ?_ 2
  let j : Fin t := ⟨i,mem_range.mp hi⟩
  have hsub : univ.filter (fun b => time b = j) ⊆ incident time hit i := fun b hb =>
    mem_filter.mpr ⟨mem_univ _, Or.inl (congrArg Fin.val (mem_filter.mp hb).2)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun b => ‖V b‖) hsub
      (fun _ _ _ => norm_nonneg _))
  rw [← sum_fiberwise _ slot]
  refine sum_le_sum fun s _ => ?_
  rw [branch time slot val w j s]
  exact norm_sum_le _ _

theorem removed (hd : 2 ≤ d) (keep : Finset α) (perm : Finset ℕ)
    (hh : ∀ b, b ∉ keep → ∃ i ∈ perm, i ∈ hit b) :
    (∑ b ∈ keep, B b).re - linear R w ≤ (d : ℝ) * ∑ i ∈ perm, M i := by
  let loss := univ \ keep
  have hs : loss ⊆ perm.biUnion (incident time hit) := by
    intro b hb
    obtain ⟨i,hi,hb⟩ := hh b (mem_sdiff.mp hb).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,Or.inr hb⟩⟩
  rw [total, ← sum_sdiff (subset_univ keep), Complex.add_re, sub_add_cancel_right]
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
  have hprice (b : α) (_ : b ∈ loss) : ‖B b‖ ≤ (d : ℝ) * ‖V b‖ := by
    rw [term,norm_mul]
    exact mul_le_mul_of_nonneg_right (slotMul_le hd _ _) (norm_nonneg _)
  refine (sum_le_sum hprice).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)).trans ?_
  exact I14.sum_biUnion_le_of_nonneg _ _ (fun b => ‖V b‖) (fun _ => norm_nonneg _)

/-- A Schur test on the total incident price, including the last issuance.
Rows can be indexed by the actual time even when the columns use a
different space, for example positions on a cycle. -/
def Test (budget : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (K : Fin (t+1) → κ → ℝ) (W : κ → ℝ) (A B₁ : ℝ),
    0 ≤ A ∧ 0 ≤ B₁ ∧ (∀ i j, 0 ≤ K i j) ∧ (∀ j, 0 ≤ W j) ∧
    (∀ i, ∑ j, K i j ≤ A) ∧ (∀ j, ∑ i, K i j ≤ B₁) ∧
    (∀ i : Fin (t+1), M i.val ≤ ∑ j, K i j * W j) ∧
    A * B₁ * (∑ j, W j ^ 2) ≤ budget

theorem price {budget : ℝ} (ht : Test time val w hit budget) :
    ∑ i ∈ range (t+1), M i ^ 2 ≤ budget := by
  obtain ⟨κ,tk,K,W,A,B₁,hA,hB,hK,hW,hr,hc,hi,hb⟩ := ht
  rw [← Fin.sum_univ_eq_sum_range]
  refine le_trans ?_ ((schur_sq_sum_le K W hA hB hK hW hr hc).trans hb)
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) (hi i) 2

end Issue

section Assembly
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (eu : Predict.Units hd Q ε h p x)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "E₀" => (scoreEOf hd Q ε h p x eu)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "W₀" => (Word d x.t)
local notation "B₀" => (principalSum hd Q ε h p x)

/-- Clean occurrences at last issuance. The same unrestricted expansion
is used on every continuation. The choice of which terms to delete is
allowed to use the whole live word. -/
def Expansion (η : H₀) (a : A₀) (X : W₀ → ℂ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (time : α → Fin x.t) (slot : α → Fin d)
    (val : α → List (Fin d) → ℂ) (hit : W₀ → α → Finset ℕ),
    (∀ b : W₀, Good x b → Issue.Test time val b (hit b) (issueRate hd ε h * E₀ b η a)) ∧
    ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∃ keep : Finset α, (∀ b, b ∉ keep → ∃ i ∈ permBare x.P w, i ∈ hit w b) ∧
      X w = ∑ b ∈ keep, Issue.term time slot val w b

theorem payment_of_expansion (heu : Predict.Nonneg hd Q ε h p x eu)
    (η : H₀) (a : A₀) (X : W₀ → ℂ) (hex : Expansion hd Q ε h p x eu η a X) :
    ∃ r : Policy d, (∀ b, Good x b → variation r b ≤ (τ₀).ξ * E₀ b η a / 4) ∧
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
        (X w).re ≤ linear r w + (τ₀).χ * E₀ w η a / 16 := by
  obtain ⟨α,ta,time,slot,val,hit,ht,hb⟩ := hex
  have hE (w) : 1 ≤ E₀ w η a := scoreB26_ge_one _ _ _ _ (fun b _ _ a => heu b a _)
    (obstacle_ge hd ε) w η a
  refine ⟨Issue.policy time slot val, fun b hgood => ?_, fun w hw hm => ?_⟩
  · refine (Issue.variation_le time slot val b (hit b)).trans
      ((Issue.price time val b (hit b) (ht b hgood)).trans ?_)
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (zero_le_one.trans (hE b))
  obtain ⟨keep,hl,he⟩ := hb w hw hm
  have hbr := x.P.sdl_bareLive_of_live w hw
  have hload := Issue.price time val w (hit w) (ht w ⟨hbr,hm⟩)
  let q := Issue.load time val w (hit w)
  have hπ : ((permBare x.P w).card : ℝ) ≤ cPiB25 d * E₀ w η a :=
    (target_pi_count_rObs (by omega : 1 ≤ d) x.P w hbr).2.2 _
      (scoreB26_ge _ _ _ _ (fun b _ _ a => heu b a _) (obstacle_ge hd ε) w η a)
  have hs : permBare x.P w ⊆ range (x.t + 1) :=
    fun j hj => mem_range.mpr (Nat.lt_succ_of_le (CritFPTAS.CA1V2J.P3.perm_bound x w j hj))
  have hs' : ∑ j ∈ permBare x.P w, q j ^ 2 ≤ issueRate hd ε h * E₀ w η a :=
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _).trans hload
  have hd' : 0 < d := by omega
  have hc := altAgyR2.cPiB25_pos d
  have hχ := (D0.tolerance_pos hd ε h).1
  have hpos := zero_lt_one.trans_le (hE w)
  have hrate : issueRate hd ε h * ((d : ℝ) ^ 2 * cPiB25 d) ≤ ((τ₀).χ / 16) ^ 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  rw [he, add_comm, ← sub_le_iff_le_add]
  refine (Issue.removed time slot val w (hit w) hd keep _ hl).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  calc
    _ ≤ (d : ℝ) ^ 2 * ((cPiB25 d * E₀ w η a) * (issueRate hd ε h * E₀ w η a)) := by
      refine mul_le_mul_of_nonneg_left ((sq_sum_le_card_mul_sum_sq
        (s := permBare x.P w) (f := q)).trans ?_) (sq_nonneg _)
      exact mul_le_mul hπ hs' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (issueRate hd ε h * ((d : ℝ) ^ 2 * cPiB25 d)) * E₀ w η a ^ 2 := by ring
    _ ≤ ((τ₀).χ / 16) ^ 2 * E₀ w η a ^ 2 := mul_le_mul_of_nonneg_right hrate (sq_nonneg _)
    _ = _ := by ring

/-- A ticket is a positive-support issue in the expansion. This local
constructor needs only transport of the surviving occurrences. In
particular no cardinality factor is paid for inactive tickets. -/
theorem sum_of_transport {α γ : Type} {s : Finset γ} {k : Finset α}
    (v : γ → ℂ) (V : α → ℂ) (f : γ → α)
    (hmap : ∀ c ∈ s, f c ∈ k)
    (hinj : ∀ c ∈ s, ∀ b ∈ s, f c = f b → c = b)
    (honto : ∀ b ∈ k, V b ≠ 0 → ∃ c ∈ s, f c = b)
    (hcost : ∀ c ∈ s, v c = V (f c)) :
    ∑ c ∈ s, v c = ∑ b ∈ k, V b := by
  have hs : s.image f ⊆ k := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    exact hmap c hc
  refine (sum_congr rfl hcost).trans ?_
  rw [← sum_image (show Set.InjOn f ↑s from fun c hc b hb => hinj c hc b hb)]
  exact sum_subset hs fun b hb hnot => by
    by_contra hv
    exact hnot (mem_image.mpr (honto b hb hv))

/-- If the paths are too short to support a short or a multi-part
component, no additional assumption about their forecasts is needed. -/
def RestAt : Prop :=
  Room (L₀).block.g x →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ η : H₀, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : A₀, Expansion hd Q ε h p x eu η a
    (fun w => principalRest hd Q ε h p x w η a u z)

/-- The policy for the genuinely higher-order signed part. -/
theorem rest_paid (heu : Predict.Nonneg hd Q ε h p x eu)
    (hx : OK (L₀).K ε p x) (hR : RestAt hd Q ε h p x eu)
    (u : U3) (hu0 : u ≠ 0) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (η : H₀) (hη : η.1 ∈ indepSets x.P.G x.P.S) (a : A₀) :
    ∃ r : Policy d, (∀ b, Good x b → variation r b ≤ (τ₀).ξ * E₀ b η a / 4) ∧
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
        (principalRest hd Q ε h p x w η a u z).re ≤ linear r w + (τ₀).χ * E₀ w η a / 16 := by
  by_cases hr : Room (L₀).block.g x
  · exact payment_of_expansion hd Q ε h p x eu heu η a _ (hR hr u hu0 hu z hz0 hz η hη a)
  have hE (b) : 0 ≤ E₀ b η a := zero_le_one.trans (scoreB26_ge_one _ _ _ _
    (fun w _ _ a => heu w a _) (obstacle_ge hd ε) b η a)
  refine ⟨0, fun b _ => ?_, fun w hw hm => ?_⟩
  · simpa [variation] using div_nonneg (mul_nonneg
      (D0.tolerance_pos hd ε h).2.2.2.1.le (hE b)) (by norm_num : (0:ℝ) ≤ 4)
  · have he : (space x w (L₀).block.g).card < 2 * ((L₀).block.g + 1) :=
      lt_of_not_ge fun hge => hr ⟨w,hw,hm,hge⟩
    rw [principalRest, short_empty hd Q ε h p x w hx.1 he, filter_empty, sum_empty,
      Complex.zero_re, linear_null, zero_add]
    exact div_nonneg (mul_nonneg (D0.tolerance_pos hd ε h).1.le (hE w)) (by norm_num)


/-! ## The coefficient test

The terminal and short-word disintegrations can contain sums of terms
of opposite signs. Matching is required only after grouping by the two
grades. In particular a one-to-one matching of the issuing table with
D8 is unnecessary. Both grades precede the choice of analytic input. -/

namespace Issue

theorem regroup {α β G : Type} [DecidableEq G] (s : Finset α) (t : Finset β)
    (f : α → G) (g : β → G) (v : α → ℂ) (V : β → ℂ)
    (hc : ∀ j, (∑ i ∈ s.filter (fun i => f i = j), v i) =
      ∑ b ∈ t.filter (fun b => g b = j), V b) (factor : G → ℂ) :
    (∑ i ∈ s, factor (f i) * v i) = ∑ b ∈ t, factor (g b) * V b := by
  let U := s.image f ∪ t.image g
  have hs : ∀ i ∈ s, f i ∈ U := fun i hi => mem_union_left _ (mem_image_of_mem f hi)
  have ht : ∀ i ∈ t, g i ∈ U := fun i hi => mem_union_right _ (mem_image_of_mem g hi)
  rw [← sum_fiberwise_of_maps_to (g := f) hs, ← sum_fiberwise_of_maps_to (g := g) ht]
  refine sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ ((congrArg (factor j * ·) (hc j)).trans ?_)
  · rw [Finset.mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  · rw [Finset.mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

variable {α : Type} [Fintype α] (time : α → Fin x.t) (slot : α → Fin d)
    (val : α → List (Fin d) → ℂ) (grade : α → A3 × ℕ)

def liftVal (u : U3) (z : ℂ) (b : α) (l : List (Fin d)) : ℂ :=
  mon (grade b).1 u * z ^ (grade b).2 * val b l

local notation "rA" => (Exists.choose (D0.activity hd ε h))
local notation "r₀" => (D0.tube hd ε h)

def radialVal (b : α) (l : List (Fin d)) : ℂ :=
  Complex.ofReal ((r₀ / rA)^2) *
    liftVal val grade (radialU hd ε h) (Complex.ofReal (Real.exp (L₀).K.ν)) b l

omit [Fintype α] in
theorem lift_bound (hgrade : ∀ b, 2 ≤ degTotal (grade b).1)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (b : α) (l : List (Fin d)) :
    ‖liftVal val grade u z b l‖ ≤ ‖radialVal hd Q ε h val grade b l‖ := by
  unfold radialVal liftVal
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
    (tube_div_act_range hd ε h).1, abs_of_pos (Real.exp_pos _)]
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact mul_le_mul (mon_scale_pow hd ε h hu (grade b).1 (hgrade b))
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)

theorem radial_test (hgrade : ∀ b, 2 ≤ degTotal (grade b).1)
    {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (w : W₀) (hit : α → Finset ℕ) (budget : ℝ)
    (ht : Test time (radialVal hd Q ε h val grade) w hit budget) :
    Test time (liftVal val grade u z) w hit budget := by
  obtain ⟨κ,tk,K,W,A,B,hA,hB,hK,hW,hr,hc,hi,hb⟩ := ht
  refine ⟨κ,tk,K,W,A,B,hA,hB,hK,hW,hr,hc,fun i => le_trans ?_ (hi i),hb⟩
  exact sum_le_sum fun b _ => lift_bound hd Q ε h val grade hgrade hu hz b _

def chosen (w : W₀) :=
  (shortOrMultiOptComps hd Q ε h p x w).filter (fun c => ¬ correction hd Q ε h p x w c)

def grades (w : W₀) (c : CutOptComp hd Q ε h p x w) : A3 × ℕ :=
  (D8.uGrade c.1.1.2,D8.zGrade c.1.1.2)

def Matches (w : W₀) (η : H₀) (a : A₀) (keep : Finset α) : Prop :=
  ∀ j : A3 × ℕ, (∑ c ∈ (chosen hd Q ε h p x w).filter (fun c => grades hd Q ε h p x w c = j),
    cutOptW hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t) c) =
    ∑ b ∈ keep.filter (fun b => grade b = j), term time slot val w b

omit [Fintype α] in
theorem specialize_match (w : W₀) (η : H₀) (a : A₀) (keep : Finset α)
    (hc : Matches hd Q ε h p x time slot val grade w η a keep) (u : U3) (z : ℂ) :
    principalRest hd Q ε h p x w η a u z =
      ∑ b ∈ keep, term time slot (liftVal val grade u z) w b := by
  refine Eq.trans ?_ ((regroup (chosen hd Q ε h p x w) keep (grades hd Q ε h p x w)
    grade (cutOptW hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t)) (term time slot val w) hc
    (fun j => mon j.1 u * z ^ j.2)).trans ?_)
  · exact sum_congr rfl fun c _ => component_factor hd Q ε h p x w c η a u z 0 (firstOrder Q x.t)
  · refine sum_congr rfl fun b _ => ?_
    unfold term coeff liftVal
    exact mul_left_comm _ _ _

end Issue

/-- A single test with the two powers of the tube ratio reserved on
each issuance. There are no u, z, v or order parameters in this test. -/
def RadialRest : Prop :=
  Room (L₀).block.g x →
  ∀ η : H₀, η.1 ∈ indepSets x.P.G x.P.S → ∀ a : A₀,
    ∃ (α : Type) (_ : Fintype α) (time : α → Fin x.t) (slot : α → Fin d)
      (val : α → List (Fin d) → ℂ) (grade : α → A3 × ℕ) (hit : W₀ → α → Finset ℕ),
      (∀ b, 2 ≤ degTotal (grade b).1) ∧
      (∀ w : W₀, Good x w → Issue.Test time (Issue.radialVal hd Q ε h val grade) w (hit w)
        (issueRate hd ε h * E₀ w η a)) ∧
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
        ∃ keep : Finset α, (∀ b, b ∉ keep → ∃ i ∈ permBare x.P w, i ∈ hit w b) ∧
          Issue.Matches hd Q ε h p x time slot val grade w η a keep

theorem rest_of_radial (hr : RadialRest hd Q ε h p x eu) : RestAt hd Q ε h p x eu := by
  intro hroom u _ hu z _ hz η hη a
  obtain ⟨α,tα,time,slot,val,grade,hit,hg,ht,hm⟩ := hr hroom η hη a
  refine ⟨α,tα,time,slot,Issue.liftVal val grade u z,hit,fun w hw =>
    Issue.radial_test hd Q ε h x time val grade hg hu hz w (hit w) _ (ht w hw),?_⟩
  intro w hw hmask
  obtain ⟨keep,hk,hc⟩ := hm w hw hmask
  exact ⟨keep,hk,Issue.specialize_match hd Q ε h p x time slot val grade w η a keep hc u z⟩

end Assembly
end CritFPTAS.CA1V2J.P16.P16K.V2CX
