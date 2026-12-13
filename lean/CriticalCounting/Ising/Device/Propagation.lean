import CriticalCounting.Ising.Device.Assembly

/-!
# The coefficient device, step (d): majorization and loss propagation for the device masses

Section 1.4 of *Critical Ising and Hard-Core Counting: compact self-contained proof*
(paper lines 179–205):

> Choose `ξ` small enough that the monotone iteration
> `T_new(x) = ξ ∑_{C∋x} w(C) ∏_{v∈C} (1 − T(v))^{−1}` has a limit with `M(T)` a sufficiently small
> constant. [...] The extra inverse factors majorize arbitrary ordered child lists, so all child
> masses are bounded by `T`. [...] Inserting a loss `a(v)` at one child costs at most a constant
> times `∑_{C∋x} w(C) e^{2∑_C T} ∑_C a`, by placing the marked child and summing all the other
> ordered placements. [...] Thus loss propagation has a constant factor per tree link, not a factor
> for path length. A local uniform loss `δ` costs at most `|V(G̃)| δ` when first injected into `M`.

This file **derives** the two analytic inputs `MassMajorized` and `DeficitPropagation` of
`Assembly.lean` for the device masses (polymers, slot lists `ord`, placements of ordered child
shapes), from two statements in the same polymer language:

* `PolymerSupersolution ξ T`: `0 ≤ T ≤ 1/8` and `ξ ∑_{C ∋ c} w(C) ∏_{v ∈ ord c C} (1 − T v)⁻¹ ≤ T c`;
* `PolymerLossProp ξ T M`: `M(markedP T A) ≤ M(A)` for `A ≥ 0`, where
  `markedP T A c = ξ ∑_{C ∋ c} w(C) ∏_{ord c C} (1 − T)⁻¹ · ∑_{v ∈ ord c C} (1 − T v)⁻¹ A v`;

and three properties of the walk norm `M` (`WalkNormLike`: positive linear domination, the site
budget `M(a) ≤ N δ` for `a ≤ δ`, and `R x ≤ M(R)` on the residual), which `walkNormLike_port`
proves for the walk norm of the port expansion (`WalkNorm.propChain`).

## Main results

* `place_le_invProd` (**the inverse factors majorize ordered child lists**): if every child shape
  `b` has `ξ^{|b|+1} cm(b, v) ≤ T v`, then `ξ^{|s|} place cm s l ≤ ∏_{v ∈ l} (1 − T v)⁻¹`.
* `exact_majorized`: `ξ^{|a|+1} exactMass a c ≤ T c`; hence `massMajorized_of`.
* `place_deficit` (**inserting the marked child**): lowering child masses from `e` to `m`
  lowers `ξ^{|s|} place` by at most `∏_l (1 − T)⁻¹ · ∑_{v ∈ l} (1 − T v)⁻¹ A(v)`, `A` the sum of the
  discounted child deficits.
* `comp_deficit`: one tree link: `ξ^{|a|+1}(exact − m)(a, ·) ≤ ξ^{|a|+1}·(local loss) +
  markedP T (children's discounted deficits)`.
* `deficitPropagation_of`: with a contraction constant `1` per link, `M` of the discounted
  deficit of a shape with `|a| + 1` components is at most `(|a| + 1) N δ`, which is
  `DeficitPropagation`.

## Relation to `Stability/` and `Loss.lean`

`Stability.Tstar` is a fixed point of `Loss.stepMass`, a half-sum over oriented cycle *words*
with the product over all sites of the cycle; `Loss.loss_propagation` bounds the word form of
`marked`. With the 2-to-1 correspondence between simple cycles and oriented rooted words (not
formalized; see `WalkNorm/Proposal.lean`), and for `ord` listing the sites without repetition,
`Tstar` satisfies `PolymerSupersolution`, and `PolymerLossProp` follows from (4) when
`(8/7)·16·ξ C_Δ ≤ 1`. These two translations are the remaining interface.
-/

noncomputable section
open Finset
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Device

open WeightedMultigraph AncestorMask PlaneShape

/-- The top-level child shapes of a forest shape. -/
def tops : PlaneShape → List PlaneShape
  | .nil => []
  | .branch a b => a :: tops b

lemma nodes_eq_tops (s : PlaneShape) : ((tops s).map fun b => b.nodes + 1).sum = s.nodes := by
  induction s with
  | nil => simp [tops, PlaneShape.nodes]
  | branch a b _ ihb =>
    simp only [tops, List.map_cons, List.sum_cons, ihb, PlaneShape.nodes]
    omega

lemma nodes_lt_of_mem_tops {s b : PlaneShape} (h : b ∈ tops s) : b.nodes < s.nodes := by
  induction s with
  | nil => simp [tops] at h
  | branch a c _ ihc =>
    simp only [tops, List.mem_cons] at h
    simp only [PlaneShape.nodes]
    rcases h with rfl | h
    · omega
    · have := ihc h; omega

section Generic

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (W : Finset V)

/-- `∏_{v ∈ l} (1 − T v)⁻¹`. -/
def invProd (T : V → ℝ) (l : List V) : ℝ := (l.map fun v => (1 - T v)⁻¹).prod

/-- `∑_{v ∈ l} (1 − T v)⁻¹ A v`. -/
def lsum (T A : V → ℝ) (l : List V) : ℝ := (l.map fun v => (1 - T v)⁻¹ * A v).sum

/-- The polymer form of the stability super-solution property of `T`. -/
def PolymerSupersolution (w : E → ℝ) (ξ : ℝ) (T : V → ℝ) : Prop :=
  (∀ v, 0 ≤ T v ∧ T v ≤ 1 / 8) ∧
    ∀ c, ξ * ∑ C ∈ H.polymersThrough c W, (∏ e ∈ C, w e) * invProd T (ord c C) ≤ T c

/-- The marked-child operator in polymer form. -/
def markedP (w : E → ℝ) (ξ : ℝ) (T A : V → ℝ) (c : V) : ℝ :=
  ξ * ∑ C ∈ H.polymersThrough c W, (∏ e ∈ C, w e) * invProd T (ord c C) * lsum T A (ord c C)

/-- The three properties of the walk norm used by the device. -/
structure WalkNormLike (Mn : (V → ℝ) → ℝ) (N : ℕ) : Prop where
  lin : ∀ {R f g : V → ℝ} {b c : ℝ}, (∀ v, 0 ≤ f v) → (∀ v, 0 ≤ g v) → 0 ≤ b → 0 ≤ c →
    (∀ v, R v ≤ b * f v + c * g v) → Mn R ≤ b * Mn f + c * Mn g
  site : ∀ {a : V → ℝ} {δ : ℝ}, 0 ≤ δ → (∀ v, a v ≤ δ) → Mn a ≤ N * δ
  sup : ∀ {R : V → ℝ}, (∀ v, 0 ≤ R v) → ∀ x ∈ W, R x ≤ Mn R

/-- **Remaining input (polymer form of (4)):** the marked-child operator contracts `M`. -/
def PolymerLossProp (w : E → ℝ) (ξ : ℝ) (T : V → ℝ) (Mn : (V → ℝ) → ℝ) : Prop :=
  ∀ A : V → ℝ, (∀ v, 0 ≤ A v) → Mn (markedP H ord W w ξ T A) ≤ Mn A

variable {H ord W}

lemma invProd_cons (T : V → ℝ) (c : V) (cs : List V) :
    invProd T (c :: cs) = (1 - T c)⁻¹ * invProd T cs := by
  simp [invProd]

lemma lsum_cons (T A : V → ℝ) (c : V) (cs : List V) :
    lsum T A (c :: cs) = (1 - T c)⁻¹ * A c + lsum T A cs := by
  simp [lsum]

lemma one_le_inv_sub {T : V → ℝ} (hT : ∀ v, 0 ≤ T v ∧ T v < 1) (v : V) : 1 ≤ (1 - T v)⁻¹ :=
  one_le_inv₀ (by linarith [(hT v).2]) |>.mpr (by linarith [(hT v).1])

lemma one_le_invProd {T : V → ℝ} (hT : ∀ v, 0 ≤ T v ∧ T v < 1) (l : List V) :
    1 ≤ invProd T l := by
  induction l with
  | nil => simp [invProd]
  | cons c cs ih =>
    rw [invProd_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_inv_sub hT c) ih

lemma lsum_nonneg {T A : V → ℝ} (hT : ∀ v, 0 ≤ T v ∧ T v < 1) (hA : ∀ v, 0 ≤ A v)
    (l : List V) : 0 ≤ lsum T A l := by
  induction l with
  | nil => simp [lsum]
  | cons c cs ih =>
    rw [lsum_cons]
    exact add_nonneg (mul_nonneg (zero_le_one.trans (one_le_inv_sub hT c)) (hA c)) ih

lemma lsum_mono {T A A' : V → ℝ} (hT : ∀ v, 0 ≤ T v ∧ T v < 1) (h : ∀ v, A v ≤ A' v)
    (l : List V) : lsum T A l ≤ lsum T A' l := by
  induction l with
  | nil => simp [lsum]
  | cons c cs ih =>
    rw [lsum_cons, lsum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (h c) (zero_le_one.trans (one_le_inv_sub hT c)))
      ih

lemma place_nonneg_of {cm : PlaneShape → V → ℝ} (hcm : ∀ a c, 0 ≤ cm a c) (s : PlaneShape)
    (l : List V) : 0 ≤ place cm s l := place_nonneg hcm s l

/-- **The extra inverse factors majorize the ordered child lists.** -/
theorem place_le_invProd {T : V → ℝ} (hT : ∀ v, 0 ≤ T v ∧ T v < 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {cm : PlaneShape → V → ℝ} (h0 : ∀ b v, 0 ≤ cm b v) (s : PlaneShape)
    (hcm : ∀ b, b.nodes < s.nodes → ∀ v, ξ ^ (b.nodes + 1) * cm b v ≤ T v) (l : List V) :
    ξ ^ s.nodes * place cm s l ≤ invProd T l := by
  induction s generalizing l with
  | nil =>
    rw [place_nil]
    simpa [PlaneShape.nodes] using one_le_invProd hT l
  | branch a b _ ihb =>
    induction l with
    | nil => rw [place_branch_nil, mul_zero]; simp [invProd]
    | cons c cs ih =>
      have ha := hcm a (by simp only [PlaneShape.nodes]; omega) c
      have hb := ihb (fun b' hb' v => hcm b' (by simp only [PlaneShape.nodes]; omega) v) (c :: cs)
      have hb0 : 0 ≤ ξ ^ b.nodes * place cm b (c :: cs) :=
        mul_nonneg (pow_nonneg hξ _) (place_nonneg h0 _ _)
      have hu : 0 < 1 - T c := by linarith [(hT c).2]
      rw [place_branch_cons, invProd_cons]
      calc ξ ^ (a.branch b).nodes * (place cm (a.branch b) cs + cm a c * place cm b (c :: cs))
          = ξ ^ (a.branch b).nodes * place cm (a.branch b) cs +
              (ξ ^ (a.nodes + 1) * cm a c) * (ξ ^ b.nodes * place cm b (c :: cs)) := by
            simp only [PlaneShape.nodes]; ring
        _ ≤ invProd T cs + T c * ((1 - T c)⁻¹ * invProd T cs) := by
            refine add_le_add ih (mul_le_mul ha ?_ hb0 (hT c).1)
            rwa [invProd_cons] at hb
        _ = (1 - T c)⁻¹ * invProd T cs := by field_simp; ring

/-- **All child masses are bounded by `T`** (per shape, discounted). -/
theorem exact_majorized {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {ξ : ℝ} (hξ : 0 ≤ ξ) {T : V → ℝ}
    (hS : PolymerSupersolution H ord W w ξ T) :
    ∀ a c, ξ ^ (a.nodes + 1) * exactMass H ord W w a c ≤ T c := by
  have hT : ∀ v, 0 ≤ T v ∧ T v < 1 := fun v => ⟨(hS.1 v).1, by linarith [(hS.1 v).2]⟩
  intro a
  induction h : a.nodes using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    intro c
    have hpl : ∀ C, ξ ^ a.nodes * place (exactMass H ord W w) a (ord c C) ≤ invProd T (ord c C) :=
      fun C => place_le_invProd hT hξ (exactMass_nonneg hw) a
        (fun b hb v => ih b.nodes (h ▸ hb) b rfl v) _
    have he : exactMass H ord W w a c =
        ∑ C ∈ H.polymersThrough c W, (∏ e ∈ C, w e) * place (exactMass H ord W w) a (ord c C) := by
      rw [← compHat_exact w a c, compHat]
    rw [he, ← h, pow_succ', mul_assoc, mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun C _ => ?_) hξ) (hS.2 c)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hpl C) (prod_nonneg fun e _ => hw e)

/-- `MassMajorized` from a polymer super-solution. -/
theorem massMajorized_of {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {ξ : ℝ} (hξ : 0 ≤ ξ) {T : V → ℝ}
    (hS : PolymerSupersolution H ord W w ξ T) : MassMajorized H ord W w ξ :=
  fun s c => (exact_majorized hw hξ hS s c).trans (hS.1 c).2

/-- The sum of the discounted deficits of the top-level children of a forest shape. -/
def Aof (e m : PlaneShape → V → ℝ) (ξ : ℝ) (s : PlaneShape) (v : V) : ℝ :=
  ((tops s).map fun b => ξ ^ (b.nodes + 1) * (e b v - m b v)).sum

lemma Aof_branch (e m : PlaneShape → V → ℝ) (ξ : ℝ) (a b : PlaneShape) (v : V) :
    Aof e m ξ (.branch a b) v = ξ ^ (a.nodes + 1) * (e a v - m a v) + Aof e m ξ b v := by
  simp [Aof, tops]

lemma Aof_nonneg {e m : PlaneShape → V → ℝ} (hme : ∀ b v, m b v ≤ e b v) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (s : PlaneShape) (v : V) : 0 ≤ Aof e m ξ s v := by
  induction s with
  | nil => simp [Aof, tops]
  | branch a b _ ihb =>
    rw [Aof_branch]
    exact add_nonneg (mul_nonneg (pow_nonneg hξ _) (sub_nonneg.mpr (hme a v))) ihb

/-- **Inserting the marked child.** -/
theorem place_deficit {T : V → ℝ} (hT : ∀ v, 0 ≤ T v ∧ T v < 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {e m : PlaneShape → V → ℝ} (hm0 : ∀ b v, 0 ≤ m b v) (hme : ∀ b v, m b v ≤ e b v)
    (s : PlaneShape) (he : ∀ b, b.nodes < s.nodes → ∀ v, ξ ^ (b.nodes + 1) * e b v ≤ T v)
    (l : List V) :
    ξ ^ s.nodes * (place e s l - place m s l) ≤ invProd T l * lsum T (Aof e m ξ s) l := by
  have he0 : ∀ b v, 0 ≤ e b v := fun b v => (hm0 b v).trans (hme b v)
  induction s generalizing l with
  | nil =>
    rw [place_nil, place_nil, sub_self, mul_zero]
    exact mul_nonneg (zero_le_one.trans (one_le_invProd hT l))
      (lsum_nonneg hT (Aof_nonneg hme hξ _) l)
  | branch a b _ ihb =>
    induction l with
    | nil => rw [place_branch_nil, place_branch_nil, sub_self, mul_zero]; simp [lsum]
    | cons c cs ih =>
      have hlt : a.nodes + 1 ≤ (a.branch b).nodes := by simp only [PlaneShape.nodes]; omega
      have hb_lt : b.nodes < (a.branch b).nodes := by simp only [PlaneShape.nodes]; omega
      have hea := he a (by omega) c
      have hY := place_le_invProd hT hξ he0 b
        (fun b' hb' v => he b' (by omega) v) (c :: cs)
      have hY0 : 0 ≤ ξ ^ b.nodes * place e b (c :: cs) :=
        mul_nonneg (pow_nonneg hξ _) (place_nonneg he0 _ _)
      have hX3 := ihb (fun b' hb' v => he b' (by omega) v) (c :: cs)
      set P := invProd T (c :: cs) with hP
      have hP0 : 0 ≤ P := zero_le_one.trans (one_le_invProd hT _)
      have hu : 0 < 1 - T c := by linarith [(hT c).2]
      have hPcs : invProd T cs = (1 - T c) * P := by
        rw [hP, invProd_cons, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
      set d := ξ ^ (a.nodes + 1) * (e a c - m a c) with hd
      have hd0 : 0 ≤ d := mul_nonneg (pow_nonneg hξ _) (sub_nonneg.mpr (hme a c))
      set q := ξ ^ (a.nodes + 1) * m a c with hq
      have hq0 : 0 ≤ q := mul_nonneg (pow_nonneg hξ _) (hm0 a c)
      have hqT : q ≤ T c := (mul_le_mul_of_nonneg_left (hme a c) (pow_nonneg hξ _)).trans hea
      set B3 := P * lsum T (Aof e m ξ b) (c :: cs) with hB3
      have hB30 : 0 ≤ B3 := mul_nonneg hP0 (lsum_nonneg hT (Aof_nonneg hme hξ _) _)
      set r := (1 - T c)⁻¹ with hr
      have hr1 : 1 ≤ r := one_le_inv_sub hT c
      set Abc := Aof e m ξ b c
      have hAbc : 0 ≤ Abc := Aof_nonneg hme hξ b c
      set Ls := lsum T (Aof e m ξ (a.branch b)) cs
      set Lb := lsum T (Aof e m ξ b) cs
      have hLbs : Lb ≤ Ls := lsum_mono hT (fun v => by
        rw [Aof_branch]
        exact le_add_of_nonneg_left (mul_nonneg (pow_nonneg hξ _) (sub_nonneg.mpr (hme a v)))) cs
      have hsplit : ξ ^ (a.branch b).nodes *
          (place e (a.branch b) (c :: cs) - place m (a.branch b) (c :: cs)) =
          ξ ^ (a.branch b).nodes * (place e (a.branch b) cs - place m (a.branch b) cs) +
            d * (ξ ^ b.nodes * place e b (c :: cs)) +
              q * (ξ ^ b.nodes * (place e b (c :: cs) - place m b (c :: cs))) := by
        rw [place_sub, hd, hq]
        simp only [PlaneShape.nodes]
        ring
      have hih := ih
      rw [hPcs] at hih
      have hB3' : B3 = P * (r * Abc + Lb) := by rw [hB3, lsum_cons]
      rw [hsplit]
      have hgoal : P * lsum T (Aof e m ξ (a.branch b)) (c :: cs) = P * (r * (d + Abc) + Ls) := by
        rw [lsum_cons, Aof_branch]
      rw [hgoal]
      have h1 : d * (ξ ^ b.nodes * place e b (c :: cs)) ≤ d * P := mul_le_mul_of_nonneg_left hY hd0
      have h2 : q * (ξ ^ b.nodes * (place e b (c :: cs) - place m b (c :: cs))) ≤ T c * B3 :=
        (mul_le_mul_of_nonneg_left hX3 hq0).trans (mul_le_mul_of_nonneg_right hqT hB30)
      have hkey : (1 - T c) * P * Ls + d * P + T c * (P * (r * Abc + Lb)) ≤
          P * (r * (d + Abc) + Ls) := by
        have hru : r * (1 - T c) = 1 := inv_mul_cancel₀ hu.ne'
        have hdiff : P * (r * (d + Abc) + Ls) - ((1 - T c) * P * Ls + d * P + T c * (P * (r * Abc + Lb)))
            = P * ((r - 1) * d + Abc + T c * (Ls - Lb)) := by
          linear_combination (P * Abc) * hru
        have hnn : 0 ≤ P * ((r - 1) * d + Abc + T c * (Ls - Lb)) :=
          mul_nonneg hP0 (add_nonneg (add_nonneg (mul_nonneg (by linarith) hd0) hAbc)
            (mul_nonneg (hT c).1 (by linarith)))
        linarith
      rw [hB3'] at h2
      linarith

/-- **One tree link.** -/
theorem comp_deficit {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {ξ : ℝ} (hξ : 0 ≤ ξ) {T : V → ℝ}
    (hS : PolymerSupersolution H ord W w ξ T) {m : PlaneShape → V → ℝ}
    (hm : Dominated H ord W w m) (a : PlaneShape) (c : V) :
    ξ ^ (a.nodes + 1) * (exactMass H ord W w a c - m a c) ≤
      ξ ^ (a.nodes + 1) * (compHat H ord W w m a c - m a c) +
        markedP H ord W w ξ T (Aof (exactMass H ord W w) m ξ a) c := by
  have hT : ∀ v, 0 ≤ T v ∧ T v < 1 := fun v => ⟨(hS.1 v).1, by linarith [(hS.1 v).2]⟩
  have hme : ∀ b v, m b v ≤ exactMass H ord W w b v := fun b v => mass_le_exact hw hm b v
  have hpd := fun C => place_deficit hT hξ (fun b v => (hm b v).1) hme a
    (fun b _ v => exact_majorized hw hξ hS b v) (ord c C)
  rw [deficit_eq, mul_add]
  refine add_le_add le_rfl ?_
  have hre : ξ ^ (a.nodes + 1) * ∑ C ∈ H.polymersThrough c W, (∏ e ∈ C, w e) *
      (place (exactMass H ord W w) a (ord c C) - place m a (ord c C)) =
      ξ * ∑ C ∈ H.polymersThrough c W, (∏ e ∈ C, w e) *
        (ξ ^ a.nodes * (place (exactMass H ord W w) a (ord c C) - place m a (ord c C))) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun C _ => ?_
    rw [pow_succ']
    ring
  rw [hre, markedP]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun C _ => ?_) hξ
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hpd C) (prod_nonneg fun e _ => hw e)

lemma Mn_list_sum {Mn : (V → ℝ) → ℝ} {N : ℕ} (hM : WalkNormLike W Mn N)
    (fs : List (V → ℝ)) (hf : ∀ f ∈ fs, ∀ v, 0 ≤ f v) :
    Mn (fun v => (fs.map fun f => f v).sum) ≤ (fs.map Mn).sum := by
  induction fs with
  | nil =>
    simpa using hM.lin (R := fun _ => (0 : ℝ)) (f := fun _ => 0) (g := fun _ => 0) (b := 0) (c := 0)
      (fun _ => le_rfl) (fun _ => le_rfl) le_rfl le_rfl (fun _ => by simp)
  | cons f fs ih =>
    have hf0 := hf f List.mem_cons_self
    have hrest : ∀ v, 0 ≤ (fs.map fun g => g v).sum := fun v =>
      List.sum_nonneg (by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact hf g (List.mem_cons_of_mem _ hg) v)
    have h := hM.lin (R := fun v => ((f :: fs).map fun g => g v).sum) (f := f)
      (g := fun v => (fs.map fun g => g v).sum) (b := 1) (c := 1) hf0 hrest zero_le_one
      zero_le_one (fun v => by simp)
    simp only [List.map_cons, List.sum_cons, one_mul] at h ⊢
    exact h.trans (add_le_add le_rfl (ih fun g hg => hf g (List.mem_cons_of_mem _ hg)))

/-- **`DeficitPropagation` from the polymer super-solution and the polymer loss propagation.** -/
theorem deficitPropagation_of {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {ξ : ℝ} (hξ : 0 < ξ)
    (hξ1 : ξ ≤ 1) {T : V → ℝ} (hS : PolymerSupersolution H ord W w ξ T)
    {Mn : (V → ℝ) → ℝ} {N : ℕ} (hM : WalkNormLike W Mn N)
    (hL : PolymerLossProp H ord W w ξ T Mn) : DeficitPropagation H ord W w ξ N := by
  intro m hm δ hδ hloss s x hx
  have hT : ∀ v, 0 ≤ T v ∧ T v < 1 := fun v => ⟨(hS.1 v).1, by linarith [(hS.1 v).2]⟩
  set e := exactMass H ord W w
  have hme : ∀ b v, m b v ≤ e b v := fun b v => mass_le_exact hw hm b v
  let D : PlaneShape → V → ℝ := fun a v => ξ ^ (a.nodes + 1) * (e a v - m a v)
  have hD0 : ∀ a v, 0 ≤ D a v := fun a v =>
    mul_nonneg (pow_nonneg hξ.le _) (sub_nonneg.mpr (hme a v))
  have hNδ : 0 ≤ (N : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ
  have hclaim : ∀ a, Mn (D a) ≤ ((a.nodes : ℝ) + 1) * (N * δ) := by
    intro a
    induction h : a.nodes using Nat.strong_induction_on generalizing a with
    | _ n ih =>
      let lam : V → ℝ := fun v => ξ ^ (a.nodes + 1) * (compHat H ord W w m a v - m a v)
      have hlam0 : ∀ v, 0 ≤ lam v := fun v =>
        mul_nonneg (pow_nonneg hξ.le _) (sub_nonneg.mpr (hm a v).2)
      have hlamδ : ∀ v, lam v ≤ δ := fun v =>
        (mul_le_of_le_one_left (sub_nonneg.mpr (hm a v).2) (pow_le_one₀ hξ.le hξ1)).trans
          (hloss a v)
      have hA0 : ∀ v, 0 ≤ Aof e m ξ a v := Aof_nonneg hme hξ.le a
      have hmk0 : ∀ v, 0 ≤ markedP H ord W w ξ T (Aof e m ξ a) v := fun v =>
        mul_nonneg hξ.le (sum_nonneg fun C _ => mul_nonneg (mul_nonneg
          (prod_nonneg fun e _ => hw e) (zero_le_one.trans (one_le_invProd hT _)))
          (lsum_nonneg hT hA0 _))
      have h1 := hM.lin (R := D a) hlam0 hmk0 zero_le_one zero_le_one
        (fun v => by simpa only [one_mul] using comp_deficit hw hξ.le hS hm a v)
      have h2 : Mn lam ≤ N * δ := hM.site hδ hlamδ
      have h3 := hL (Aof e m ξ a) hA0
      have hAsum : Mn (Aof e m ξ a) ≤ ((tops a).map fun b => Mn (D b)).sum := by
        have hAeq : Aof e m ξ a = fun v => (((tops a).map D).map fun f => f v).sum := by
          funext v
          simp only [Aof, List.map_map, Function.comp_def, D]
        rw [hAeq]
        refine (Mn_list_sum hM ((tops a).map D) ?_).trans (le_of_eq ?_)
        · intro f hf v
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hf
          exact hD0 b v
        · simp only [List.map_map, Function.comp_def]
      have hbs : ((tops a).map fun b => Mn (D b)).sum ≤
          ((tops a).map fun b => ((b.nodes : ℝ) + 1) * (N * δ)).sum := by
        refine List.sum_le_sum fun b hb => ?_
        exact ih b.nodes (h ▸ nodes_lt_of_mem_tops hb) b rfl
      have hcount : ((tops a).map fun b => ((b.nodes : ℝ) + 1) * (N * δ)).sum =
          (a.nodes : ℝ) * (N * δ) := by
        rw [List.sum_map_mul_right]
        congr 1
        rw [← nodes_eq_tops a, Nat.cast_list_sum, List.map_map]
        congr 1
        refine List.map_congr_left fun b _ => ?_
        simp
      rw [hcount, h] at hbs
      calc Mn (D a) ≤ 1 * Mn lam + 1 * Mn (markedP H ord W w ξ T (Aof e m ξ a)) := h1
        _ ≤ N * δ + n * (N * δ) := by linarith
        _ = ((n : ℝ) + 1) * (N * δ) := by ring
  have hx' := hM.sup (hD0 s) x hx
  have hc := hclaim s
  have hpos : 0 < ξ ^ (s.nodes + 1) := pow_pos hξ _
  have hxi : (ξ⁻¹) ^ (s.nodes + 1) * ξ ^ (s.nodes + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hξ.ne', one_pow]
  have heq : e s x - m s x = (ξ⁻¹) ^ (s.nodes + 1) * D s x := by
    simp only [D]; rw [← mul_assoc, hxi, one_mul]
  rw [heq]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr hξ.le) _)
  calc D s x ≤ ((s.nodes : ℝ) + 1) * (N * δ) := hx'.trans hc
    _ ≤ ((s.nodes : ℝ) + 1) * (((N : ℝ) + 1) * δ) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hδ) ?_
        positivity
    _ = _ := by ring

end Generic

/-! ### The walk norm of the port expansion -/

section Port

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The walk norm `M` of the proposal chain of the port expansion, on the residual `U`. -/
def portM (t : Sym2 V → ℝ) {Δ : ℕ} (P : PortAssignment G Δ) (hΔ : 2 ≤ Δ)
    (U : Finset (V × Fin Δ)) : (V × Fin Δ → ℝ) → ℝ :=
  (WalkNorm.propChain (ofSimpleGraph G t) (portFst P) (portSnd P) hΔ (endPort_injective t P) U).M

/-- The walk norm of the port expansion has the three properties used by the device. -/
theorem walkNormLike_port (t : Sym2 V → ℝ) {Δ : ℕ} (P : PortAssignment G Δ) (hΔ : 2 ≤ Δ)
    (U : Finset (V × Fin Δ)) :
    WalkNormLike U (portM t P hΔ U) (Fintype.card (V × Fin Δ)) where
  lin hf hg hb hc h := WalkNorm.Chain.M_le_lin _ hf hg hb hc h
  site hδ ha := WalkNorm.Chain.M_le_site_budget _ hδ ha
  sup hR _x hx := WalkNorm.le_M_of_mem (ofSimpleGraph G t) (portFst P) (portSnd P) hΔ
    (endPort_injective t P) U hR hx

/-- **The end-to-end Ising algorithm with the coefficient device, analytic inputs in polymer
form.** As `portExpansion_algorithm_eps_of_device`, with `DeficitPropagation` and `MassMajorized`
derived from a polymer super-solution `T U` of the stability step and the polymer form of the loss
propagation (4) for the walk norm of the port expansion, at every query. 

Review note: conditional correctness only; see `portExpansion_algorithm_eps_of_device`
(`Tape2Accurate` is satisfiable by exact exponential-time values, no cost model). -/
theorem portExpansion_algorithm_eps_of_device_polymer [Nonempty V] (t : Sym2 V → ℝ) {Δ : ℕ}
    (P : PortAssignment G Δ) (hΔ : 3 ≤ Δ) (ht : ∀ e ∈ G.edgeSet, |t e| ≤ 1 / ((Δ : ℝ) - 1))
    (ord : V × Fin Δ → Finset ((V × Fin (Δ - 1)) ⊕ G.edgeSet) → List (V × Fin Δ))
    (hord : (portExpansion t P).IsOrientation ord) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (T : Finset (V × Fin Δ) → V × Fin Δ → ℝ)
    (m : Finset (V × Fin Δ) → PlaneShape → V × Fin Δ → ℝ)
    (est : Finset (V × Fin Δ) → V × Fin Δ → ℕ → PlaneShape → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (order : List (V × Fin Δ)) (hnd : order.Nodup) (hall : ∀ p, p ∈ order) :
    let K := truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε (ratioConst Δ)
    let η := oracleTol K (Fintype.card V * Δ : ℕ) ε (ratioConst Δ)
    let N := Fintype.card (V × Fin Δ)
    (∀ p ∈ queries univ order,
      Dominated (portExpansion t P) ord p.1 (envPort G Δ) (m p.1) ∧
      (∀ a c, compHat (portExpansion t P) ord p.1 (envPort G Δ) (m p.1) a c - m p.1 a c ≤
        devLoss K N ξ η) ∧
      (∀ k, k + 1 ≤ K → Tape2Accurate (portExpansion t P) ord p.1 (envPort G Δ) (m p.1) p.2 k
        (est p.1 p.2 k) (devTape K ξ η)) ∧
      PolymerSupersolution (portExpansion t P) ord p.1 (envPort G Δ) ξ (T p.1) ∧
      PolymerLossProp (portExpansion t P) ord p.1 (envPort G Δ) ξ (T p.1)
        (portM t P (by omega) p.1)) →
    let orc := fun U x j => devValue (m U) (est U x (j - 1)) x (j - 1)
    0 < algorithm orc K order ∧
      |Real.log (algorithm orc K order) - Real.log (ZSimple G t)| ≤ ε := by
  intro K η N h
  have hw : ∀ e, 0 ≤ envPort G Δ e := fun e => (envPort_pos hΔ e).le
  refine portExpansion_algorithm_eps_of_device t P hΔ ht ord hord hξ hξ1 m est hε hε1 order hnd
    hall ?_
  intro p hp
  obtain ⟨hm, hloss, hacc, hS, hL⟩ := h p hp
  exact ⟨hm, hloss, hacc,
    deficitPropagation_of hw hξ hξ1 hS (walkNormLike_port t P (by omega) p.1) hL,
    massMajorized_of hw hξ.le hS⟩

end Port

end CriticalCounting.Ising.Device
