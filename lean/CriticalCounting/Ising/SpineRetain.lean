import CriticalCounting.Ising.Device.Assembly

/-!
# Allocation-sensitive retained components and the signed coefficient

A slot is closed by a skip. Consecutive launches at that slot are counted by
`batches`. Local retention can inspect the *entire* vector of batch counts.
It is not a constant rescaling of the envelope and need not factor across
siblings. The discount ξ is charged once per cycle, including the root.

The only mass equation used below is local, with child *totals* as inputs.
We prove its lift to an actual law on Device.candidates, restore the discount
in the signed query, and use Device.shape_bias_thinned with the EXACT envelope
as reference. Positive rows alone require an integration guarantee. This file
does not assert that the local law or the resulting estimates are computable.

Integration notes (review). Scope and relation to Device. This file generalizes the device lane's retained law: the special case L s x C rs = ξ·∏_{e∈C} w e (constant in rs) gives pre = ξ^{s.nodes+1}·compHat w m' and retained = ξ-scaled Device.retφ w m' with m' s x = ξ^{-(s.nodes+1)} b s x. This identification is not yet proved here. Allocation dependence is local to one component: L may read the child shape, the entry, the cycle and the per-slot count vector of its direct children (and, through its definition, the children's masses b), but not child configurations, sibling subtrees or any cap shared across components. This covers IsingSpine (1), L = ξ w(C) R(C,r), with a per-component counter cap; Capped then requires R ∈ [0,1], which is an input. `query_error` replaces Device.Tape2Accurate with an estimation premise stated against the allocation-sensitive normalized law `law`. It does not prove that `law` is the product of locally normalized component laws, and it does not bound its deficit term. That term includes, besides downward rounding, the thinning loss ξ·w(C) - L(C,r). The intended bridge is Down + Capped ⇒ Device.Dominated w m', with local loss compHat(m') - m' = ξ^{-(nodes+1)}[(ξ^{nodes+1}compHat(m') - pre) + (pre - b)]. Through that bridge, deficit_budget, mass_le_exact and Propagation.lean would apply unchanged. Until the bridge is proved, the end-to-end theorem portExpansion_algorithm_eps_of_device still uses the uniform rescaling retφ and Tape2Accurate. No open device step (2-to-1 bridge, explicit one-component tape, Tape 2) is closed here.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-retain (sha256 6186a9d0...); rechecked here.
-/

noncomputable section
open Finset PowerSeries
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Retain
open WeightedMultigraph AncestorMask PlaneShape Device

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

abbrev Tree (E : Type*) := (_ : Finset E) × CycleForest E
abbrev Local (V E : Type*) := PlaneShape → V → Finset E → List ℕ → ℝ

def bump : List ℕ → List ℕ
  | [] => [1]
  | j :: js => (j+1) :: js

/-- The vector of direct-child counts, one entry per slot, even if labels repeat. -/
def batches : CycleForest E → List ℕ
  | .nil => []
  | .skip F => 0 :: batches F
  | .cons _ _ F => bump (batches F)

/-- Integrate the ordered children against their masses, keeping the entire
allocation as an argument of the test. No evaluation by the algorithm is implied. -/
def slots (b : PlaneShape → V → ℝ) : PlaneShape → List V → (List ℕ → ℝ) → ℝ
  | .nil, l, g => g (List.replicate l.length 0)
  | .branch _ _, [], _ => 0
  | .branch a t, v :: vs, g =>
    slots b (.branch a t) vs (fun rs => g (0 :: rs)) +
      b a v * slots b t (v :: vs) (fun rs => g (bump rs))
termination_by s l _ => (s.nodes, l.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.left _ _ (by simp only [PlaneShape.nodes]; omega)

variable (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (W : Finset V)

/-- Split the actual unmasked set into a skip and a full first component,
not just a cycle. The first child's descendants are grouped with it. -/
theorem heads (a t : PlaneShape) (v : V) (vs : List V) (g : CycleForest E → ℝ) :
    ∑ F ∈ unmaskedSet H ord W (.branch a t) (v :: vs), g F =
      (∑ F ∈ unmaskedSet H ord W (.branch a t) vs, g (.skip F)) +
      ∑ T ∈ candidates H ord W v a, ∑ F ∈ unmaskedSet H ord W t (v :: vs),
        g (.cons T.1 T.2 F) := by
  have hd : Disjoint ((unmaskedSet H ord W (.branch a t) vs).image CycleForest.skip)
      ((H.polymersThrough v W).biUnion fun C =>
        (unmaskedSet H ord W a (ord v C) ×ˢ unmaskedSet H ord W t (v :: vs)).image
          fun q => CycleForest.cons C q.1 q.2) := by
    refine disjoint_left.2 fun F hu hw => ?_
    obtain ⟨F', _, rfl⟩ := mem_image.1 hu
    simp at hw
  rw [unmaskedSet_branch_cons, sum_union hd, sum_image (fun _ _ _ _ h => CycleForest.skip.inj h)]
  congr 1
  rw [candidates, sum_sigma, sum_biUnion]
  · refine sum_congr rfl fun C _ => ?_
    rw [sum_image]
    · rw [sum_product]
    · intro u _ z _ h
      exact Prod.ext (CycleForest.cons.inj h).2.1 (CycleForest.cons.inj h).2.2
  · intro C _ D _ hne
    refine disjoint_left.2 fun F hu hw => hne ?_
    obtain ⟨u, _, rfl⟩ := mem_image.1 hu
    obtain ⟨z, _, h⟩ := mem_image.1 hw
    exact (CycleForest.cons.inj h).1.symm

def forest (L : Local V E) : List V → CycleForest E → ℝ
  | [], _ => 1
  | _ :: _, .nil => 1
  | _ :: vs, .skip F => forest L vs F
  | v :: vs, .cons C K F =>
    L (PlaneShape.erase K) v C (batches K) * forest L (ord v C) K * forest L (v :: vs) F

def tree (L : Local V E) (s : PlaneShape) (x : V) (T : Tree E) : ℝ :=
  L s x T.1 (batches T.2) * forest ord L (ord x T.1) T.2

/-- Eliminate every child but not its launch slot. The test need not be
positive, multiplicative, or independent across slots. -/
theorem integrate (L : Local V E) (b : PlaneShape → V → ℝ) (s : PlaneShape)
    (hm : ∀ a : PlaneShape, a.nodes < s.nodes → ∀ v,
      ∑ T ∈ candidates H ord W v a, tree ord L a v T = b a v)
    (l : List V) (g : List ℕ → ℝ) :
    ∑ F ∈ unmaskedSet H ord W s l, forest ord L l F * g (batches F) = slots b s l g := by
  induction s generalizing l g with
  | nil =>
    induction l generalizing g with
    | nil => simp [unmaskedSet_nil_nil, forest, batches, slots]
    | cons v vs ih =>
      rw [unmaskedSet_nil_cons, sum_image (fun _ _ _ _ h => CycleForest.skip.inj h)]
      simp only [forest, batches]
      have h := ih (fun rs => g (0 :: rs))
      rw [slots] at h
      rw [slots, List.length_cons, List.replicate_succ]
      exact h
  | branch a t _ iht =>
    induction l generalizing g with
    | nil => rw [unmaskedSet_branch_nil, sum_empty, slots]
    | cons v vs ih =>
      rw [heads, slots]
      congr 1
      · simpa only [forest, batches] using ih (fun rs => g (0 :: rs))
      · have ha : a.nodes < (PlaneShape.branch a t).nodes := by simp only [nodes]; omega
        have ht : t.nodes < (PlaneShape.branch a t).nodes := by simp only [nodes]; omega
        rw [← hm a ha v, sum_mul]
        refine sum_congr rfl fun T hT => ?_
        rw [← iht (fun u hu => hm u (hu.trans ht)) (v :: vs) (fun rs => g (bump rs)), mul_sum]
        refine sum_congr rfl fun F _ => ?_
        rw [forest, batches, (mem_candidates H ord).1 hT |>.2, tree, mul_assoc]

/-- One unrounded component with its child masses supplied. -/
def pre (L : Local V E) (b : PlaneShape → V → ℝ) (s : PlaneShape) (x : V) : ℝ :=
  ∑ C ∈ H.polymersThrough x W, slots b s (ord x C) (L s x C)

def Down (L : Local V E) (b : PlaneShape → V → ℝ) : Prop :=
  ∀ s x, 0 ≤ b s x ∧ b s x ≤ pre H ord W L b s x

/-- Zero pre-mass has zero rounded mass; the quotient is then defined as zero. -/
def retained (L : Local V E) (b : PlaneShape → V → ℝ) : Local V E :=
  fun s x C rs => b s x / pre H ord W L b s x * L s x C rs

variable {H ord W} {L : Local V E} {b : PlaneShape → V → ℝ}

/-- Local normalization implies actual tree mass, including empty rows. -/
theorem total (hd : Down H ord W L b) (s : PlaneShape) (x : V) :
    ∑ T ∈ candidates H ord W x s, tree ord (retained H ord W L b) s x T = b s x := by
  induction h : s.nodes using Nat.strong_induction_on generalizing s x with
  | _ n ih =>
    have hr : b s x / pre H ord W L b s x * pre H ord W L b s x = b s x := by
      rcases ((hd s x).1.trans (hd s x).2).eq_or_lt with hz | hp
      · have hb : b s x = 0 := le_antisymm (hz ▸ (hd s x).2) (hd s x).1
        rw [hb, zero_div, zero_mul]
      · exact div_mul_cancel₀ _ hp.ne'
    refine Eq.trans ?_ hr
    conv_rhs => arg 2; unfold pre
    rw [candidates, sum_sigma, mul_sum]
    refine sum_congr rfl fun C _ => ?_
    rw [← integrate H ord W (retained H ord W L b) b s
      (fun a ha v => ih a.nodes (h ▸ ha) a v rfl) (ord x C) (L s x C), mul_sum]
    refine sum_congr rfl fun K _ => ?_
    change (b s x / pre H ord W L b s x * L s x C (batches K)) *
      forest ord (retained H ord W L b) (ord x C) K = _
    ring

/-- At most one discounted cycle factor per component, for every allocation. -/
def Capped (L : Local V E) (ξ : ℝ) (w : E → ℝ) : Prop :=
  ∀ s x C rs, 0 ≤ L s x C rs ∧ L s x C rs ≤ ξ * ∏ e ∈ C, w e

variable {ξ : ℝ} {w : E → ℝ}

theorem capped_retained (hd : Down H ord W L b) (hL : Capped L ξ w) :
    Capped (retained H ord W L b) ξ w := by
  intro s x C rs
  have hA := (hd s x).1.trans (hd s x).2
  have hu : b s x / pre H ord W L b s x ≤ 1 := by
    rcases hA.eq_or_lt with hz | hp
    · rw [← hz, div_zero]; exact zero_le_one
    · exact div_le_one_of_le₀ (hd s x).2 hp.le
  exact ⟨mul_nonneg (div_nonneg (hd s x).1 hA) (hL s x C rs).1,
    (mul_le_of_le_one_left (hL s x C rs).1 hu).trans (hL s x C rs).2⟩

theorem forest_bound (hL : Capped L ξ w) {l : List V} {F : CycleForest E}
    (hF : Unmasked ord H W l F) :
    0 ≤ forest ord L l F ∧ forest ord L l F ≤ ξ ^ F.size * F.weight w := by
  induction F generalizing l with
  | nil => cases l <;> simp [forest, CycleForest.size, CycleForest.weight]
  | skip F ih =>
    cases l with
    | nil => simp [Unmasked] at hF
    | cons v vs => rw [forest, CycleForest.size, CycleForest.weight]; exact ih hF
  | cons C K F ihK ihF =>
    cases l with
    | nil => simp [Unmasked] at hF
    | cons v vs =>
      rw [Unmasked] at hF
      obtain ⟨c0, c1⟩ := hL (PlaneShape.erase K) v C (batches K)
      obtain ⟨k0, k1⟩ := ihK hF.2.1
      obtain ⟨f0, f1⟩ := ihF hF.2.2
      rw [forest, CycleForest.size, CycleForest.weight, pow_succ, pow_add]
      refine ⟨mul_nonneg (mul_nonneg c0 k0) f0, ?_⟩
      exact (mul_le_mul (mul_le_mul c1 k1 k0 (c0.trans c1)) f1 f0
        (mul_nonneg (c0.trans c1) (k0.trans k1))).trans_eq (by ring)

theorem tree_bound (hd : Down H ord W L b) (hL : Capped L ξ w) {s : PlaneShape} {x : V}
    {T : Tree E} (hT : T ∈ candidates H ord W x s) :
    0 ≤ tree ord (retained H ord W L b) s x T ∧
    tree ord (retained H ord W L b) s x T ≤ ξ ^ (s.nodes + 1) * envW w T := by
  have hr := capped_retained hd hL
  have ht := ((mem_candidates H ord).1 hT).1
  obtain ⟨c0, c1⟩ := hr s x T.1 (batches T.2)
  obtain ⟨f0, f1⟩ := forest_bound hr ht.2.1
  rw [tree, envW, ← ht.2.2, pow_succ]
  exact ⟨mul_nonneg c0 f0, (mul_le_mul c1 f1 f0 (c0.trans c1)).trans_eq (by ring)⟩

/-- The positive-row probability law, extended by zero on dropped rows. -/
def law (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (W : Finset V)
    (L : Local V E) (b : PlaneShape → V → ℝ) (s : PlaneShape) (x : V) (T : Tree E) : ℝ :=
  tree ord (retained H ord W L b) s x T / b s x

theorem normalized (hd : Down H ord W L b) (hL : Capped L ξ w) (s : PlaneShape) (x : V) :
    (∀ T ∈ candidates H ord W x s, 0 ≤ law H ord W L b s x T) ∧
    (∑ T ∈ candidates H ord W x s, law H ord W L b s x T) = (if b s x = 0 then 0 else 1) ∧
    (∀ T ∈ candidates H ord W x s, b s x * law H ord W L b s x T =
      tree ord (retained H ord W L b) s x T) := by
  refine ⟨fun _ hT => div_nonneg (tree_bound hd hL hT).1 (hd s x).1, ?_, ?_⟩
  · unfold law
    rw [← sum_div, total hd s x]
    by_cases hz : b s x = 0
    · rw [if_pos hz, hz, zero_div]
    · rw [if_neg hz, div_self hz]
  · intro T hT
    unfold law
    by_cases hz : b s x = 0
    · have hs := total hd s x
      rw [hz] at hs
      have hzT := (sum_eq_zero_iff_of_nonneg (fun _ hu => (tree_bound hd hL hu).1)).mp hs T hT
      rw [hz, zero_mul, hzT]
    · exact mul_div_cancel₀ _ hz

/-- Device.retφ is used solely at the exact mass. It agrees with the
envelope on candidates, even when some components have zero total mass. -/
theorem exact_reference (hw : ∀ e, 0 ≤ w e) {s : PlaneShape} {x : V}
    {T : Tree E} (hT : T ∈ candidates H ord W x s) :
    treeWt ord (retφ H ord W w (exactMass H ord W w)) s x T = envW w T := by
  classical
  have hd := dominated_exact (H := H) (ord := ord) (W := W) hw
  have he := shape_bias hw hd s x (fun U => if T = U then 1 else 0)
    (by intro U _; split_ifs <;> simp)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, if_pos hT, sub_self] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

/-- The spine estimates the masked edge ratios without the order sign.
Both the mask and all signed edge factors come from Device.obs. -/
def mean (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (W : Finset V)
    (L : Local V E) (b : PlaneShape → V → ℝ) (w : E → ℝ) (s : PlaneShape) (x : V) : ℝ :=
  ∑ T ∈ candidates H ord W x s, law H ord W L b s x T * obs H ord w x 0 T

/-- The discounted mass need only be dominated pointwise by the discounted
envelope. In particular we do not compare to uniform thinning at mass b. -/
theorem signed_bias (hd : Down H ord W L b) (hL : Capped L ξ w)
    (hw : ∀ e, |H.t e| ≤ w e) (hξ : 0 < ξ) (x : V) (k : ℕ)
    {s : PlaneShape} (hs : s ∈ layer k) :
    |(ξ⁻¹) ^ (k+1) * b s x * ((-1) ^ k * mean H ord W L b w s x) -
      ∑ T ∈ candidates H ord W x s, envW w T * obs H ord w x k T| ≤
    exactMass H ord W w s x - (ξ⁻¹) ^ (k+1) * b s x := by
  let q := (ξ⁻¹) ^ (k+1)
  let kept := fun T => q * tree ord (retained H ord W L b) s x T
  have hq : 0 ≤ q := by unfold q; positivity
  have hw0 : ∀ e, 0 ≤ w e := fun e => (abs_nonneg _).trans (hw e)
  have hm := dominated_exact (H := H) (ord := ord) (W := W) hw0
  have hle : ∀ T ∈ candidates H ord W x s,
      0 ≤ kept T ∧ kept T ≤ treeWt ord (retφ H ord W w (exactMass H ord W w)) s x T := by
    intro T hT
    obtain ⟨ht0, ht1⟩ := tree_bound hd hL hT
    rw [mem_layer.mp hs] at ht1
    refine ⟨mul_nonneg hq ht0, (mul_le_mul_of_nonneg_left ht1 hq).trans_eq ?_⟩
    rw [exact_reference hw0 hT, ← mul_assoc]
    unfold q
    rw [← mul_pow, inv_mul_cancel₀ hξ.ne', one_pow, one_mul]
  have hb := shape_bias_thinned hw hm x k s kept hle
  have ht : ∑ T ∈ candidates H ord W x s, kept T = q * b s x := by
    unfold kept
    rw [← mul_sum, total hd]
  have ho : ∑ T ∈ candidates H ord W x s, kept T * obs H ord w x k T =
      q * b s x * ((-1)^k * mean H ord W L b w s x) := by
    unfold mean
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    have he : obs H ord w x k T = (-1)^k * obs H ord w x 0 T := by
      unfold obs
      rw [pow_zero, one_mul, mul_assoc]
    unfold kept
    rw [he, ← (normalized hd hL s x).2.2 T hT]
    ring
  rw [ht, ho, sub_self, zero_add] at hb
  exact hb

/-- Restore the order sign *once*, outside the normalized spine means. -/
def query (b : PlaneShape → V → ℝ) (ξ : ℝ) (est : PlaneShape → ℝ) (x : V) (k : ℕ) : ℝ :=
  ∑ s ∈ layer k, (ξ⁻¹) ^ (k+1) * b s x * ((-1)^k * est s)

/-- Direct comparison to the real coefficient. The left error is measured
against the allocation-sensitive law; there is no Tape2Accurate premise
about a different measure. On a zero root mass the estimate is arbitrary. -/
theorem query_error (hord : H.IsOrientation ord) (hd : Down H ord W L b)
    (hL : Capped L ξ w) (hw : ∀ e, |H.t e| ≤ w e) (hw0 : ∀ e, 0 < w e)
    (hξ : 0 < ξ) (x : V) (k : ℕ) (est : PlaneShape → ℝ) (δ : ℝ)
    (ha : ∀ s ∈ layer k, 0 < b s x → |est s - mean H ord W L b w s x| ≤ δ) :
    |query b ξ est x k - coeff (k+1) (H.Bser W x)| ≤
    (∑ s ∈ layer k, (ξ⁻¹) ^ (k+1) * b s x * δ) +
      ∑ s ∈ layer k, (exactMass H ord W w s x - (ξ⁻¹) ^ (k+1) * b s x) := by
  rw [query, coeff_succ_eq_sum_obs H ord hord (fun e => (hw0 e).ne'),
    ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  have hb := signed_bias hd hL hw hξ x k hs
  refine (abs_sub_le _ ((ξ⁻¹) ^ (k+1) * b s x * ((-1)^k * mean H ord W L b w s x)) _).trans
    (add_le_add ?_ hb)
  rcases (hd s x).1.eq_or_lt with hz | hp
  · rw [← hz, mul_zero, zero_mul, zero_mul, zero_mul, sub_self, abs_zero]
  · have hq : 0 ≤ (ξ⁻¹) ^ (k+1) * b s x := by positivity
    rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg hq, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    exact mul_le_mul_of_nonneg_left (ha s hs hp) hq

end CriticalCounting.Ising.Spine.Retain

