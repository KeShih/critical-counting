import Mathlib.MeasureTheory.Function.Floor
import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K_P3a_cx
import CritFPTAS.CA1V2_P16_alt_agy_SiteGas

/-!
# Numerical error markers in the optional sum

Use B21 on the actual optional components. A component containing a numerical
error receives a marker at every site of its extended support. At the evaluation
point the factors cancel exactly. At zero the error component is absent. For a
compatible set, the degree at each site is at most one even when a component
contains many stopped links. This lets us use a single vector of marker prices
for all deletions. The remaining square test concerns the divided weights.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.V2CX
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16
open Classical altAgy.W2
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Markers
open SCCube MvPolynomial
variable {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]

def sys (F : γ → Finset ι) (hne : ∀ c, (F c).Nonempty) : PlacementSys ι γ where
  supp := F
  supp_nonempty := hne
  conflict c d := (F c ∩ F d).Nonempty
  conflict_refl c := by simpa using hne c
  conflict_symm _ _ h := by rwa [inter_comm]
  conflict_meet _ _ h := h

variable (F : γ → Finset ι) (hne : ∀ c, (F c).Nonempty)
  (bad : γ → Prop) (H : ι → ℝ)

def scale (c : γ) : ℝ := ∏ i ∈ F c, max 1 (H i)

def gain (c : γ) : ℝ := min 1 (∑ i ∈ F c, min 1 (H i))

/-- A real price sufficient for both polydisk bounds of B21. -/
def price (r : γ → ℝ) (c : γ) : ℝ :=
  if bad c then r c / scale F H c / gain F H c else r c

def poly (b : γ → ℂ) (c : γ) : MvPolynomial ι ℂ :=
  if bad c then C (b c / (scale F H c : ℂ)) * ∏ i ∈ F c, X i else C (b c)

theorem scale_pos (c : γ) : 0 < scale F H c :=
  prod_pos fun _ _ => lt_max_of_lt_left one_pos

include hne in
theorem gain_pos (hH : ∀ i, 0 < H i) (c : γ) : 0 < gain F H c :=
  lt_min one_pos (sum_pos (fun i _ => lt_min one_pos (hH i)) (hne c))

theorem restore (b : γ → ℂ) (c : γ) :
    MvPolynomial.eval (fun i => ((max 1 (H i) : ℝ) : ℂ)) (poly F bad H b c) = b c := by
  unfold poly
  split
  · have hs : (scale F H c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos F H c).ne'
    simp only [map_mul, eval_C, map_prod, eval_X]
    rw [show (∏ i ∈ F c, ((max 1 (H i) : ℝ) : ℂ)) = (scale F H c : ℂ) by
      simp [scale], div_mul_cancel₀ _ hs]
  · simp

include hne in
theorem zero (b : γ → ℂ) (c : γ) :
    MvPolynomial.eval 0 (poly F bad H b c) = if bad c then 0 else b c := by
  by_cases hb : bad c
  · obtain ⟨i, hi⟩ := hne c
    simp only [poly, if_pos hb, map_mul, map_prod, eval_X, Pi.zero_apply]
    rw [prod_eq_zero hi (by rfl), mul_zero]
  · simp [poly, hb]

theorem multiaffine (b : γ → ℂ) (A : Finset γ) (ha : (sys F hne).Allowed A) (i : ι) :
    degreeOf i (∏ c ∈ A, poly F bad H b c) ≤ 1 := by
  have h (c : γ) : degreeOf i (poly F bad H b c) ≤ if i ∈ F c then 1 else 0 := by
    unfold poly
    split
    · refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
      simp [degreeOf_X]
    · rw [degreeOf_C]
      exact Nat.zero_le _
  refine (degreeOf_prod_le _ _ _).trans ((sum_le_sum fun c _ => h c).trans ?_)
  by_cases hi : ∃ c ∈ A, i ∈ F c
  · obtain ⟨c, hc, hi⟩ := hi
    rw [sum_eq_single_of_mem c hc, if_pos hi]
    intro d hd hne'
    exact if_neg (fun hdi => ha d hd c hc hne' ⟨i, mem_inter.mpr ⟨hdi, hi⟩⟩)
  · push Not at hi
    rw [sum_eq_zero fun c hc => if_neg (hi c hc)]
    exact Nat.zero_le _

include hne in
theorem disk (hH : ∀ i, 0 < H i) (b : γ → ℂ) (r : γ → ℝ)
    (hr : ∀ c, ‖b c‖ ≤ r c) (c : γ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖MvPolynomial.eval z (poly F bad H b c)‖ ≤ price F bad H r c ∧
    ‖MvPolynomial.eval z (poly F bad H b c) - MvPolynomial.eval 0 (poly F bad H b c)‖ ≤
      price F bad H r c * ∑ i ∈ F c, min 1 (H i) := by
  rw [zero F hne]
  have hr0 := (norm_nonneg _).trans (hr c)
  have hs := scale_pos F H c
  have hg := gain_pos F hne H hH c
  have hk := div_nonneg hr0 hs.le
  by_cases hb : bad c
  · simp only [price, poly, if_pos hb, sub_zero, map_mul, eval_C, map_prod, eval_X, norm_mul,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, norm_prod]
    have h1 : ‖b c‖ / scale F H c * ∏ i ∈ F c, ‖z i‖ ≤ r c / scale F H c :=
      (mul_le_of_le_one_right (by positivity)
        (prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hz i))).trans
        (div_le_div_of_nonneg_right (hr c) hs.le)
    refine ⟨h1.trans (le_div_self hk hg (min_le_left _ _)), h1.trans ?_⟩
    calc
      _ = r c / scale F H c / gain F H c * gain F H c := (div_mul_cancel₀ _ hg.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg hk hg.le)
  · simp only [price, poly, if_neg hb, eval_C, sub_self, norm_zero]
    exact ⟨hr c, mul_nonneg hr0 (sum_nonneg fun i _ => le_min zero_le_one (hH i).le)⟩

open altAgy.DartHardCore

theorem part_sum (b : γ → ℂ) (Y : Finset ι) :
    MvPolynomial.eval (fun i => ((max 1 (H i) : ℝ) : ℂ))
        ((sys F hne).partSumPoly (poly F bad H b)
          (univ \ (univ.filter fun c => (F c ∩ Y).Nonempty))) =
      dartPartSum univ F (fun _ => (∅ : Finset PEmpty)) b ∅ (univ \ Y) := by
  simp only [PlacementSys.partSumPoly, map_sum, map_prod, restore, dartPartSum]
  refine sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [mem_filter, mem_powerset, subset_univ, true_and, DartAdm, disjoint_empty_left, and_true]
  have h1 (c : γ) : c ∈ univ \ (univ.filter fun c => (F c ∩ Y).Nonempty) ↔ F c ⊆ univ \ Y := by
    simp only [mem_sdiff, mem_univ, mem_filter, true_and]
    exact ⟨fun h i hi => mem_sdiff.mpr ⟨mem_univ _, fun hy => h ⟨_, mem_inter.mpr ⟨hi, hy⟩⟩⟩,
      fun h ⟨i, hi⟩ => (mem_sdiff.mp (h (mem_inter.mp hi).1)).2 (mem_inter.mp hi).2⟩
  constructor
  · rintro ⟨hs, ha⟩
    exact ⟨fun c hc => (h1 c).mp (hs hc),
      fun c hc d hd hn => disjoint_iff_inter_eq_empty.mpr
        (not_nonempty_iff_eq_empty.mp (ha c hc d hd hn))⟩
  · rintro ⟨hs, ha⟩
    exact ⟨fun c hc => (h1 c).mpr (hs c hc), fun c hc d hd hn he =>
      he.ne_empty (disjoint_iff_inter_eq_empty.mp (ha hc hd hn))⟩

/-- B21 at all deletions. The sign of each clean coefficient survives. -/
theorem bound (hH : ∀ i, 0 < H i) (b : γ → ℂ) (r : γ → ℝ)
    (hr : ∀ c, ‖b c‖ ≤ r c) {δ : ℝ} (hδ : 0 < δ) (Y : Finset ι) :
    ‖dartPartSum univ F (fun _ => (∅ : Finset PEmpty)) b ∅ (univ \ Y)‖ ≤
      Real.exp ((∑ c, if bad c then 0 else b c).re +
        (b20C δ + 1) * (sys F hne).Qsum δ (price F bad H r) univ + 2 * ∑ i, H i ^ 2) *
      Real.exp (δ * Y.card) := by
  have k := disk F hne bad H hH b r hr
  have he := (sys F hne).b21 (poly F bad H b) (price F bad H r) δ 1 hδ one_pos H
    (fun i => (hH i).le) 1 (fun c z hz => (k c z hz).1)
    (fun c z hz => by simpa only [one_mul, sys] using (k c z hz).2)
    (multiaffine F hne bad H b) Y (univ.filter fun c => (F c ∩ Y).Nonempty)
    (fun _ hc => (mem_filter.mp hc).2)
  simp only [one_mul, one_pow, Nat.cast_one, mul_one, zero F hne, part_sum F hne] at he
  rw [← Real.exp_add]
  refine he.trans_eq ?_
  congr 1
  ring

end Markers
open altAgy P3acx SC.Words
section Concrete
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "δ₀" => (δK hd ε h)

/-- All U4 errors are marked, including in multi-part placements. Both U2
corrections are marked in short rows. Optional placements are Z4-free. -/
def numerical (c : Γ) : Prop :=
  ∃ I ∈ c.1.1.2, ∃ q ∈ D4.rows I.recd, (∃ g j, q.1.term = .u4E g j) ∨
    (D4.short q.1 = true ∧ (q.1.term = .u2lo ∨ ∃ j, q.1.term = .u2hi j))

/-- N16 changes, including changes inside a larger component, may
also be put under B21. Their first-power cost is then paid by the
square of a terminal marker. -/
def correction (c : Γ) : Prop :=
  numerical hd Q ε h p x w c ∨ c ∈ n16EOptComps hd Q ε h p x w ∨
    ∃ I ∈ c.1.1.2, ∃ q ∈ D4.rows I.recd, ∃ j, q.1.term = .n16E j

def sites (c : Γ) : Finset (Site' x) := footprint' L₀ x c.1.1.2
local notation "F₀" => (sites hd Q ε h p x w)
local notation "N₀" => (numerical hd Q ε h p x w)

theorem occupied (c : Γ) : (F₀ c).Nonempty :=
  optF_nonempty_site' x hd Q ε h p w c

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z : ℂ)
local notation "W₀" => (cutOptW hd Q ε h p x w η a u z 0 (firstOrder Q x.t))

def clean : ℂ := ∑ c : Γ, if N₀ c then 0 else W₀ c

def principalSum : ℂ :=
  ∑ c : Γ, if correction hd Q ε h p x w c then 0 else W₀ c

def shortClean : ℂ :=
  ∑ c ∈ shortOrMultiOptComps hd Q ε h p x w, if N₀ c then 0 else W₀ c

theorem partition :
    clean hd Q ε h p x w η a u z =
      (∑ c ∈ predOptComps hd Q ε h p x w, W₀ c) +
      (∑ c ∈ n16EOptComps hd Q ε h p x w, W₀ c) + shortClean hd Q ε h p x w η a u z := by
  unfold clean shortClean
  rw [optComp_sum_partition hd Q ε h p x w]
  have hz : (∑ c ∈ u4EOptComps hd Q ε h p x w, if N₀ c then 0 else W₀ c) = 0 := by
    apply sum_eq_zero
    intro c hc
    obtain ⟨_, hlen, hc'⟩ := mem_filter.mp hc
    obtain ⟨I, hI⟩ := List.length_eq_one_iff.mp hlen
    have hm : I ∈ c.1.1.2 := hI ▸ List.mem_cons_self
    obtain ⟨q, hq, ht⟩ := (hc' I hm).2
    exact if_pos ⟨I, hm, q, hq, .inl ht⟩
  rw [hz, add_zero]
  refine congrArg (· + _) (congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_))
  · intro c hc
    apply if_neg
    rintro ⟨I, hi, q, hq, he⟩
    have ht := ((mem_filter.mp hc).2.2 I hi).2 q hq
    rcases he with ⟨g, j, he⟩ | ⟨he, _⟩
    · exact isPredRow_ne_u4E ht g j he
    · simp [isPredRow_short_false ht] at he
  · intro c hc
    apply if_neg
    rintro ⟨I, hi, q, hq, he⟩
    obtain ⟨_, hs, ht⟩ := (mem_filter.mp hc).2.2 I hi
    rcases he with ⟨g, j, he⟩ | ⟨he, _⟩
    · exact ht q hq g j he
    · simp [hs q hq] at he

/-- Only predictable singles and a subset of the short or multi-part
components survive in the principal sum. -/
def principalRest : ℂ :=
  ∑ c ∈ (shortOrMultiOptComps hd Q ε h p x w).filter
    (fun c => ¬ correction hd Q ε h p x w c), W₀ c

theorem principal_partition :
    principalSum hd Q ε h p x w η a u z =
      (∑ c ∈ predOptComps hd Q ε h p x w, W₀ c) + principalRest hd Q ε h p x w η a u z := by
  let bad := correction hd Q ε h p x w
  have hp (c : Γ) (hc : c ∈ predOptComps hd Q ε h p x w) : ¬ bad c := by
    have hi := (mem_filter.mp hc).2.2
    rintro (⟨I,hiI,q,hq,hc'⟩ | hn | ⟨I,hiI,q,hq,j,hj⟩)
    · have ht := (hi I hiI).2 q hq
      rcases hc' with ⟨g, j, he⟩ | ⟨he, _⟩
      · exact isPredRow_ne_u4E ht g j he
      · simp [isPredRow_short_false ht] at he
    · obtain ⟨I,hI⟩ := List.exists_mem_of_ne_nil _ c.2.2.1
      exact ((mem_filter.mp hn).2.2 I hI).1 (hi I hI)
    · have ht := (hi I hiI).2 q hq
      rcases ht.2.2 with ⟨_,ht | ⟨i,ht⟩⟩ | ⟨_,ht⟩ <;> simp [ht] at hj
  have hn : (∑ c ∈ n16EOptComps hd Q ε h p x w, if bad c then (0 : ℂ) else W₀ c) = 0 :=
    sum_eq_zero fun _ hc => if_pos (Or.inr (Or.inl hc))
  have hz : (∑ c ∈ u4EOptComps hd Q ε h p x w, if bad c then (0 : ℂ) else W₀ c) = 0 := by
    apply sum_eq_zero
    intro c hc
    obtain ⟨I,hI⟩ := List.exists_mem_of_ne_nil _ c.2.2.1
    obtain ⟨q,hq,ht⟩ := ((mem_filter.mp hc).2.2 I hI).2
    exact if_pos (Or.inl ⟨I,hI,q,hq,Or.inl ht⟩)
  unfold principalSum principalRest
  rw [optComp_sum_partition hd Q ε h p x w, hn, hz, add_zero, add_zero, sum_filter]
  refine congrArg₂ (· + ·) (sum_congr rfl fun c hc => if_neg (hp c hc)) ?_
  exact sum_congr rfl fun c _ => by simp only [ite_not]

def loadSq (H : Site' x → ℝ) : ℝ :=
  (Markers.sys F₀ (occupied hd Q ε h p x w)).Qsum δ₀
    (Markers.price F₀ N₀ H (atRadius hd Q ε h p x w η a)) univ

theorem delete_bound (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m) (H : Site' x → ℝ) (hH : ∀ i, 0 < H i) (Y : Finset (Site' x)) :
    ‖optional' hd Q ε h p x w η a u z v θ (univ \ Y)‖ ≤
      Real.exp ((clean hd Q ε h p x w η a u z).re +
        (SCCube.b20C δ₀ + 1) * loadSq hd Q ε h p x w η a H + 2 * ∑ i, H i ^ 2) *
      Real.exp (δ₀ * Y.card) := by
  have he := Markers.bound F₀ (occupied hd Q ε h p x w) N₀ H hH
    (cutOptW hd Q ε h p x w η a u z v θ) (atRadius hd Q ε h p x w η a)
    (atRadius_le hd Q ε h p x w η a u hu z hz v θ) (δK_pos hd ε h) Y
  have ho : cutOptW hd Q ε h p x w η a u z v θ = W₀ :=
    funext (order_free hd Q ε h p x w η a u z v θ)
  unfold clean
  rw [← ho]
  exact he

theorem masked_bm (bad : Γ → Prop) (hx : OK (L₀).K ε p x) (hw : x.P.live w) :
    P8.BM (fun y => ∑ c : Γ, if bad c then (0 : ℂ) else cutOptW hd Q ε h p x w y a u z 0 (firstOrder Q x.t) c) := by
  refine P8.BM.sum univ (f := fun c (y : H₀) =>
      if bad c then 0 else cutOptW hd Q ε h p x w y a u z 0 (firstOrder Q x.t) c) fun c _ => ?_
  by_cases hn : bad c
  · simp only [if_pos hn]
    exact P8.BM.const _
  simp only [if_neg hn]
  have hc : c.1.1.2 ∈ D8.placements L₀ p x w := by
    rw [← P21.Occurrence.placed_map L₀ p x w]
    exact List.mem_map.mpr ⟨_, c.1.2, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
  have he : (fun y => cutOptW hd Q ε h p x w y a u z 0 (firstOrder Q x.t) c) =
      fun y => mon (D8.uGrade c.1.1.2) u * z ^ D8.zGrade c.1.1.2 *
        Fibre.raw hd Q ε h p x w y a 1 1 0 (firstOrder Q x.t) i := by
    funext y
    rw [component_factor hd Q ε h p x w c y a u z 0 (firstOrder Q x.t),
      raw_eq_rawExact hd Q ε h p x w y a 1 1 0 (firstOrder Q x.t) hx hw i, hi]
    all_goals rfl
  rw [he]
  exact (P8.BM.const _).mul (raw_bounded hd Q ε h p x w a (firstOrder Q x.t) i)

theorem clean_bm (hx : OK (L₀).K ε p x) (hw : x.P.live w) :
    P8.BM (fun y => clean hd Q ε h p x w y a u z) :=
  masked_bm hd Q ε h p x w a u z N₀ hx hw

end Concrete

/-- Simultaneous finite refinement of a finite list of bounded measurable
complex observables. Only their real parts enter the signed budget. -/
theorem bins {α ι : Type} [MeasurableSpace α] [Fintype ι] (f : ι → α → ℂ)
    (hf : ∀ i, P8.BM (f i)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : MeasurableSpace Y) (_ : MeasurableSingletonClass Y)
      (k : α → Y), Measurable k ∧
        ∀ x y, k x = k y → ∀ i, (f i x).re ≤ (f i y).re + 1/4 := by
  choose B hB hB' using fun i => (hf i).2
  let M := ∑ i, B i
  have hb (i : ι) (x : α) : |(f i x).re| ≤ M :=
    (Complex.abs_re_le_norm _).trans ((hB' i x).trans
      (single_le_sum (f := B) (fun j _ => hB j) (mem_univ i)))
  let J := Set.Icc ⌊-4*M⌋ ⌊4*M⌋
  let k (x : α) (i : ι) : J := ⟨⌊4 * (f i x).re⌋,
    Int.floor_mono (by linarith only [(abs_le.mp (hb i x)).1]),
    Int.floor_mono (by linarith only [(abs_le.mp (hb i x)).2])⟩
  refine ⟨ι → J, inferInstance, inferInstance, inferInstance, k, ?_, ?_⟩
  · refine measurable_pi_lambda _ fun i => Measurable.subtype_mk (f := fun x => ⌊4 * (f i x).re⌋) ?_
    exact Measurable.floor (f := fun x => 4 * (f i x).re)
      (measurable_const.mul (Complex.continuous_re.measurable.comp (hf i).1))
  intro x y hxy i
  have he : ⌊4 * (f i x).re⌋ = ⌊4 * (f i y).re⌋ :=
    congrArg Subtype.val (congrFun hxy i)
  have hu := Int.lt_floor_add_one (4 * (f i x).re)
  rw [he] at hu
  linarith only [hu, Int.floor_le (4 * (f i y).re)]

section Refinement
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "f₀" => (euStatic hd Q ε h p x)
local notation "E₀" => (scoreE hd Q ε h p x)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "W₀" => (Word d x.t)
local notation "q₀" => (Score.view hd Q ε h p x)
local notation "B₀" => (clean hd Q ε h p x)

variable (target : Word d x.t → D6.Sample (plan hd Q ε h) p x →
  D7.Cover (plan hd Q ε h) p x → U3 → ℂ → ℂ)

def CoversTarget (f : Units hd Q ε h p x) (u : U3) (z : ℂ) (y : H₀) (a : A₀) (r : Policy d) (err : ℝ) : Prop :=
  (∀ b, Good x b → variation r b ≤ (τ₀).ξ * scoreEOf hd Q ε h p x f b y a) ∧
  ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    y.1 ∈ indepSets x.P.G x.P.S →
    (target w y a u z).re ≤ linear r w + 5 * (τ₀).χ * scoreEOf hd Q ε h p x f w y a / 32 + err

/-- The policy may depend on the whole hidden sample. It is predictable
in the bare word, and only finitely many policies are used in the integral. -/
theorem quantizeTarget
    (hbm : ∀ w : W₀, x.P.live w → ∀ a u z, P8.BM (fun y => target w y a u z))
    (eu : Units hd Q ε h p x) (he : Predict.Nonneg hd Q ε h p x eu)
    (hpay : Paid hd Q ε h p x eu) (u : U3) (z : ℂ)
    (hp : ∀ (y : H₀), y.1 ∈ indepSets x.P.G x.P.S → ∀ a : A₀,
      ∃ r, CoversTarget hd Q ε h p x target eu u z y a r 0) :
    ∃ D : P16.Data hd Q ε h p x, D.eu = pay hd Q ε h p x eu ∧
      ∀ (y : H₀) (a : A₀) (v : ℂ), CoversTarget hd Q ε h p x target eu u z y a (D.lp y a u z v) (1/4) := by
  let I := {w : W₀ // x.P.live w} × A₀
  let f (i : I) (y : H₀) := target i.1.val y i.2 u z
  obtain ⟨Y, tY, mY, sY, k, hk, hbin⟩ := bins f
    (fun i => hbm i.1.val i.1.property i.2 u z)
  let T := Score.View hd Q ε h p x × Y
  let key (y : H₀) : T := (q₀ y, k y)
  have hm : Measurable key := (Score.view_meas hd Q ε h p x).prodMk hk
  have hall (t : T) (a : A₀) : ∃ r, ∀ y, key y = t →
      CoversTarget hd Q ε h p x target eu u z y a r (1/4) := by
    by_cases hs : ∃ y : H₀, key y = t ∧ y.1 ∈ indepSets x.P.G x.P.S
    · obtain ⟨y, rfl, hy⟩ := hs
      obtain ⟨r, hr, hcov⟩ := hp y hy a
      refine ⟨r, fun y' he => ?_⟩
      have hev : q₀ y' = q₀ y := congrArg Prod.fst he
      have hE (w : W₀) : scoreEOf hd Q ε h p x eu w y' a = scoreEOf hd Q ε h p x eu w y a :=
        congrArg (fun q => eu w a q + D0.obstacle hd ε * (1 + SCB26.rObs x.P x.t w)) hev
      refine ⟨fun b hb => by rw [hE]; exact hr b hb, fun w hw hmask _ => ?_⟩
      rw [hE]
      have h1 := hcov w hw hmask hy
      rw [add_zero] at h1
      exact (hbin _ _ (congrArg Prod.snd he) (⟨w,hw⟩,a)).trans (add_le_add h1 le_rfl)
    · refine ⟨0, fun y hy => ⟨fun b _ => ?_, fun w _ _ hη => (hs ⟨y, hy, hη⟩).elim⟩⟩
      have hE : 1 ≤ scoreEOf hd Q ε h p x eu b y a :=
        scoreB26_ge_one _ _ _ _ (fun b _ _ a => he b a _) (obstacle_ge hd ε) b y a
      have hn := mul_nonneg (D0.tolerance_pos hd ε h).2.2.2.1.le (zero_le_one.trans hE)
      simpa [variation] using hn
  choose r hr using hall
  have hi (g : T → ℝ) : Integrable (fun y => g (key y)) (D7.sampleLaw L₀ p x) := by
    have := D7.sampleLaw_prob L₀ p x hd (P6.grid hd Q ε h p x).2.1
    exact Integrable.of_bound ((measurable_of_finite g).comp hm).aestronglyMeasurable
      (∑ t, ‖g t‖) (ae_of_all _ fun _ => single_le_sum (fun _ _ => norm_nonneg _) (mem_univ _))
  let D : P16.Data hd Q ε h p x := {
    eu := pay hd Q ε h p x eu
    lp := fun y a _ _ _ => r (key y) a
    nonneg := fun w _ _ a => he w a _
    moment := hpay
    meas := fun w a => (measurable_of_finite (eu w a)).comp (Score.view_meas hd Q ε h p x)
    exp_int := fun _ _ _ b => hi (fun t => ∑ a, coverWt L₀ p x a *
      bareE x.P Q x.n x.T x.t (fun w _ => Real.exp
        (2 * linear (r t a) w + 2 * b * (eu w a t.1 +
          D0.obstacle hd ε * (1 + SCB26.rObs x.P x.t w))))) }
  exact ⟨D, rfl, fun y a _ => hr _ a y rfl⟩

def CoversAt (f : Units hd Q ε h p x) (u : U3) (z : ℂ) (y : H₀) (a : A₀) (r : Policy d) (err : ℝ) : Prop :=
  (∀ b, Good x b → variation r b ≤ (τ₀).ξ * scoreEOf hd Q ε h p x f b y a) ∧
  ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    y.1 ∈ indepSets x.P.G x.P.S →
    (B₀ w y a u z).re ≤ linear r w + 5 * (τ₀).χ * scoreEOf hd Q ε h p x f w y a / 32 + err

/-- The policy may depend on the whole hidden sample. It is predictable
in the bare word, and only finitely many policies are used in the integral. -/
theorem quantizeAt (eu : Units hd Q ε h p x) (he : Predict.Nonneg hd Q ε h p x eu)
    (hpay : Paid hd Q ε h p x eu) (hx : OK (L₀).K ε p x) (u : U3) (z : ℂ)
    (hp : ∀ (y : H₀), y.1 ∈ indepSets x.P.G x.P.S → ∀ a : A₀,
      ∃ r, CoversAt hd Q ε h p x eu u z y a r 0) :
    ∃ D : P16.Data hd Q ε h p x, D.eu = pay hd Q ε h p x eu ∧
      ∀ (y : H₀) (a : A₀) (v : ℂ), CoversAt hd Q ε h p x eu u z y a (D.lp y a u z v) (1/4) :=
  quantizeTarget hd Q ε h p x B₀ (fun w hw a u z => clean_bm hd Q ε h p x w a u z hx hw)
    eu he hpay u z hp

def CoversClean (u : U3) (z : ℂ) (y : H₀) (a : A₀) (r : Policy d) (err : ℝ) : Prop :=
  (∀ b, Good x b → variation r b ≤ (τ₀).ξ * E₀ b y a) ∧
  ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    y.1 ∈ indepSets x.P.G x.P.S →
    (B₀ w y a u z).re ≤ linear r w + 5 * (τ₀).χ * E₀ w y a / 32 + err

theorem quantize (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (u : U3) (z : ℂ)
    (hp : ∀ (y : H₀), y.1 ∈ indepSets x.P.G x.P.S → ∀ a : A₀,
      ∃ r, CoversClean hd Q ε h p x u z y a r 0) :
    ∃ D : P16.Data hd Q ε h p x, D.eu = pay hd Q ε h p x f₀ ∧
      ∀ (y : H₀) (a : A₀) (v : ℂ), CoversClean hd Q ε h p x u z y a (D.lp y a u z v) (1/4) :=
  quantizeAt hd Q ε h p x f₀ (euStatic_nonneg hd Q ε h p x) (euStatic_paid hd Q ε h p x ht) hx u z hp

end Refinement
/-! ## A first-power test for the numerical corrections

Leave out one site i from the normalizing product in the load at i. The
remaining sum at i is allowed to be large. The marker at i can be chosen
after this sum is known. This gives a first-power test, even with many
errors in one component. -/

namespace Markers
open SCCube
variable {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
variable (F : γ → Finset ι) (hne : ∀ c, (F c).Nonempty)
  (bad : γ → Prop) (δ : ℝ) (r : γ → ℝ)

def omitScale (L : ι → ℝ) (i : ι) (c : γ) :=
  ∏ j ∈ (F c).erase i, max 1 (L j)

def principal (i : ι) : ℝ :=
  ∑ c ∈ univ.filter (fun c => i ∈ F c),
    if bad c then 0 else Real.exp (δ * (F c).card) * r c

def errors (L : ι → ℝ) (i : ι) : ℝ :=
  ∑ c ∈ univ.filter (fun c => i ∈ F c),
    if bad c then Real.exp (δ * (F c).card) * r c / omitScale F L i c else 0

theorem omit_pos (L : ι → ℝ) (i : ι) (c : γ) : 0 < omitScale F L i c :=
  prod_pos fun _ _ => lt_max_of_lt_left one_pos

theorem errors_nn (hr : ∀ c, 0 ≤ r c) (L : ι → ℝ) (i : ι) :
    0 ≤ errors F bad δ r L i := by
  refine sum_nonneg fun c _ => ?_
  split
  · exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hr c)) (omit_pos F L i c).le
  · exact le_rfl

theorem compensate (L H : ι → ℝ) (hH : ∀ i, 0 < H i) (hL : ∀ i, L i ≤ H i)
    (c : γ) (i : ι) (hi : i ∈ F c) :
    omitScale F L i c * H i ≤ scale F H c * gain F H c := by
  have hrest : omitScale F L i c ≤ omitScale F H i c :=
    prod_le_prod (fun _ _ => zero_le_one.trans (le_max_left _ _))
      fun j _ => max_le_max le_rfl (hL j)
  have hg : min 1 (H i) ≤ gain F H c :=
    le_min (min_le_left _ _) (single_le_sum (f := fun j => min 1 (H j))
      (fun j _ => le_min zero_le_one (hH j).le) hi)
  have hm : max 1 (H i) * min 1 (H i) = H i := by
    rcases le_total 1 (H i) with he | he
    · rw [max_eq_right he, min_eq_left he, mul_one]
    · rw [max_eq_left he, min_eq_right he, one_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (scale_pos F H c).le)
  rw [scale, ← prod_erase_mul _ _ hi, mul_assoc, hm]
  exact mul_le_mul_of_nonneg_right hrest (hH i).le

theorem normalized_site (hr : ∀ c, 0 ≤ r c) (L H : ι → ℝ)
    (hH : ∀ i, 0 < H i) (hL : ∀ i, L i ≤ H i) (i : ι) :
    (sys F hne).load δ (price F bad H r) univ i ≤
      principal F bad δ r i + errors F bad δ r L i / H i := by
  unfold principal errors PlacementSys.load
  rw [sum_div, ← sum_add_distrib]
  refine sum_le_sum fun c hc => ?_
  have hi : i ∈ F c := (mem_filter.mp hc).2
  change Real.exp (δ * (F c).card) * price F bad H r c ≤ _
  by_cases hb : bad c
  · simp only [price, if_pos hb, zero_add, ← mul_div_assoc, ← div_mul_eq_div_div]
    exact div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (hr c))
      (mul_pos (omit_pos F L i c) (hH i)) (compensate F L H hH hL c i hi)
  · simp [price, hb]

/-- First-power numerical estimate with a free balancing parameter t.
The budgets q and e are respectively for the squared loads and the markers. -/
def FirstMass (q e : ℝ) : Prop :=
  (∑ i, principal F bad δ r i ^ 2) ≤ q / 4 ∧
  ∃ (L : ι → ℝ) (t : ℝ), 0 < t ∧
    (∑ i, L i ^ 2) ≤ e / 4 ∧
    t * (∑ i, errors F bad δ r L i) ≤ e / 2 ∧
    (∑ i, errors F bad δ r L i) / t ≤ q / 4

theorem normalized_of_firstMass (hr : ∀ c, 0 ≤ r c) {q e : ℝ} (he : 0 < e)
    (hM : FirstMass F bad δ r q e) :
    ∃ H : ι → ℝ, (∀ i, 0 < H i) ∧
      (sys F hne).Qsum δ (price F bad H r) univ ≤ q ∧ (∑ i, H i ^ 2) ≤ e := by
  obtain ⟨hp, L, t, ht, hL, htL, hLt⟩ := hM
  let B := errors F bad δ r L
  have hB : ∀ i, 0 ≤ B i := errors_nn F bad δ r hr L
  let n := (Fintype.card ι : ℝ)
  let s := (e / 4) / (n + 1)
  have hs : 0 < s := by unfold s n; positivity
  let H (i : ι) := Real.sqrt (L i ^ 2 + t * B i + s)
  have hH (i : ι) : 0 < H i := Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (mul_nonneg ht.le (hB i))) hs)
  have heq (i : ι) : H i ^ 2 = L i ^ 2 + t * B i + s :=
    Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg ht.le (hB i))) hs.le)
  have hLH (i : ι) : L i ≤ H i := by
    nlinarith only [heq i, hH i, hs, mul_nonneg ht.le (hB i)]
  refine ⟨H, hH, ?_, ?_⟩
  · let P := principal F bad δ r
    have heach (i : ι) : ((sys F hne).load δ (price F bad H r) univ i)^2 ≤
        2 * P i ^ 2 + 2 * (B i / t) := by
      have h0 : 0 ≤ (sys F hne).load δ (price F bad H r) univ i := by
        refine sum_nonneg fun c _ => mul_nonneg (Real.exp_pos _).le ?_
        unfold price
        split
        · exact div_nonneg (div_nonneg (hr c) (scale_pos F H c).le) (gain_pos F hne H hH c).le
        · exact hr c
      have hsq : (B i / H i) ^ 2 ≤ B i / t := by
        rw [div_pow, div_le_div_iff₀ (pow_pos (hH i) _) ht]
        have hh : t * B i ≤ H i ^ 2 := by linarith only [heq i, hs, sq_nonneg (L i)]
        nlinarith only [mul_le_mul_of_nonneg_left hh (hB i)]
      refine (pow_le_pow_left₀ h0 (normalized_site F hne bad δ r hr L H hH hLH i) 2).trans ?_
      change (P i + B i / H i)^2 ≤ _
      nlinarith only [hsq, sq_nonneg (P i - B i / H i)]
    refine (sum_le_sum fun i _ => heach i).trans ?_
    rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← sum_div]
    change (∑ i, B i) / t ≤ _ at hLt
    change (∑ i, P i ^ 2) ≤ _ at hp
    linarith only [hLt, hp]
  · simp_rw [heq, sum_add_distrib]
    rw [sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hn : n * s ≤ e / 4 := by
      have h : s * (n + 1) = e / 4 := div_mul_cancel₀ _ (by unfold n; positivity)
      linarith
    change t * (∑ i, B i) ≤ _ at htL
    change _ + _ + n * s ≤ _
    linarith only [hn, hL, htL]

end Markers

end CritFPTAS.CA1V2J.P16.P16K.V2CX
