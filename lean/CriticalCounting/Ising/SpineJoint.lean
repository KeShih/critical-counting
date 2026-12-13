import CriticalCounting.Integration.Tapes.GramBounds
import CriticalCounting.Ising.SpinePool

/-!
# Positive compact block support and an exact two-use change formula

The same selected representatives can be used for the ordinary acceptance
test and for a signed test averaged over an independent exterior. This
file does not assume product structure for either observable. Only a
state and the actual child indices are kept in a candidate. Zero-weight
transitions are removed, not normalized, and parent rows of mass zero
need no exception.

Integration notes (review). Review note (2026-12-13). This module works at the level of an abstract MarkovForest T with abstract Tests D (bounded accept and signed Factor families, emitted label sets) and an abstract Exterior E (a subprobability π, a bounded signed outside test, blocked label sets). It formalizes IsingSpine.txt §4 at that level. Choice restricts the compact block candidates (node state, one index per child) to strictly positive weight, with total weight 1 for every parent state (mixWt_sum), so zero-mass parent states need no exception. hyb_change writes one postorder replacement exactly as a sum of Cut.changeOf over parent states. joint_Q and joint_N identify the two prefix moments with the Q and N of a SpineGram.Cut built from T, D and E (jointCut). bucket telescopes these into a Pool.Bucket for (rootAvg − T.integral) of the acceptance product and of the signed observable, given Step at every node. zero_root and root_support show that root representatives of any Supported sweep lie in the support of T.law. This closes, at the abstract level, SpineGram's open items 'summation over boundary states and telescoping over cuts' and 'restriction of greedy candidates to the transition support'. It also closes SpinePool's 'identifying the chain's increments with the actual postorder replacements', but only for the Bucket component. It discharges NO premise of SpineLayer.canonical_query or SpineAnalytic.canonical_analytic: hy (Pool.Hybrid for every positive row) remains a premise. Not done here: instantiating T := Raw.tape and D, E for an Ising row (a,x) (the Raw.checks gates, the Batch.proposal readout, signs and masks, the frozen exterior pi_x); the Swap data (the floor γ ≤ ΣQ, which is not linked to canonical_kept's δ/max(1,3dξ2^B), the lists H, F, the value identity b − a = value H F − ΣJ/ΣQ of route (6), and a common L across length buckets, which needs zero padding); the row chain; and the identification of the start with mean … capLaw …. bucket's Bucket has L = N, the forest size, and averages over M^{#roots} root slots. It matches Swap's M-slot avg only for a single-root forest such as the Raw line tape, and this is not shown. Step and Supported have no witness in this file. They are satisfiable: jointCut at t reads R only at nodes > t, Choice is nonempty, and an exact φ (ζ = 0) together with greedySeq works through an mkReps-style recursion over Choice. But neither that recursion nor an exterior oracle (route §5) is constructed. 'No product structure' means that Factors may have arbitrary arity. The cross-cut coupling is still restricted to label avoidance, and a full-arity Factor makes the touched/rest split degenerate, so it cannot support an efficiency claim. Supported/Chosen and the telescope parallel Compact.Sweep and sweep_error. This module is not imported by CriticalCounting.lean (split build). This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-joint (sha256 a0a37f45...); rechecked here.
-/

noncomputable section
open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration.Tapes.MarkovForest
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Positive

variable {N M : ℕ} [NeZero M] {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  (T : MarkovForest N σ) (t : Fin N) (y : Option σ)

def support (m : ℕ) : Finset (Compact.Block T t m) :=
  univ.filter (fun b => 0 < Compact.weight T t y b)

abbrev Choice (m : ℕ) := ↥(support T t y m)

def mixWt (c : Choice T t y M) : ℝ := Compact.weight T t y c.val

theorem mixWt_pos (c : Choice T t y M) : 0 < mixWt T t y c :=
  (mem_filter.mp c.property).2

theorem transition_pos (c : Choice T t y M) : 0 < T.κ t y c.val.1 := by
  have h := mixWt_pos T t y c
  rw [mixWt, Compact.weight] at h
  exact pos_of_mul_pos_left h uw_nonneg

theorem card_le {k : ℕ} (h : (T.children t).card ≤ k) :
    Fintype.card (Choice T t y M) ≤ Fintype.card σ * M ^ k :=
  (Fintype.card_le_of_injective (fun c : Choice T t y M => c.val)
    Subtype.val_injective).trans (Compact.block_card_le T t h)

/-- Suppressing zero weights leaves all integrals unchanged. -/
theorem sum_support (F : Compact.Block T t M → ℝ) :
    (∑ c : Choice T t y M, mixWt T t y c * F c.val) =
      ∑ b : Compact.Block T t M, Compact.weight T t y b * F b := by
  refine Fintype.sum_of_injective (fun c : Choice T t y M => c.val)
    Subtype.val_injective _ _ (fun b hb => ?_) (fun _ => rfl)
  have hz : Compact.weight T t y b = 0 := by
    by_contra h
    exact hb ⟨⟨b, mem_filter.mpr ⟨mem_univ b, lt_of_le_of_ne
      (Compact.row_nonneg T t y b) (Ne.symm h)⟩⟩, rfl⟩
  rw [hz, zero_mul]

theorem mixWt_sum : (∑ c : Choice T t y M, mixWt T t y c) = 1 := by
  simpa only [mul_one, Compact.row_sum] using
    (sum_support T t y (M := M) (fun _ => 1))

def unpack (c : Choice T t y M) : Blk N σ M := Compact.expand T t c.val

/-- The exact pre-update mixture for an arbitrary observable. -/
theorem old_mix (R : Reps N σ M) (x : Fin N → σ) (F : (Fin N → σ) → ℝ) :
    (∑ b, T.blkLaw t y b * F (T.blockAsg t R x b)) =
      ∑ c : Choice T t y M, mixWt T t y c * F (T.blockAsg t R x (unpack T t y c)) := by
  let g := fun b : Compact.Block T t M => F (T.blockAsg t R x (Compact.expand T t b))
  refine Eq.trans ?_ ((Compact.sum_block T t y g).trans (sum_support T t y g).symm)
  refine sum_congr rfl fun b _ => ?_
  simp only [g, Compact.block_fill]

abbrev Prefix (n : ℕ) (s : Type) (m : ℕ) := (Fin n → s) × (Fin n → Fin m)

def insertAt (R : Reps N σ M) (c : Choice T t y M) (p : Prefix N σ M) : Fin N → σ :=
  T.blockAsg t R (T.decode (t.val + 1) R p.1 p.2) (unpack T t y c)

def moment (R : Reps N σ M) (F : (Fin N → σ) → ℝ) (c : Choice T t y M) : ℝ :=
  ∑ p : Prefix N σ M, T.qW t y p * F (insertAt T t y R c p)

abbrev Picks (m : ℕ) := (v : Option σ) → ℕ → Choice T t v m

def Chosen (R : Reps N σ M) (c : Picks T t M) : Prop :=
  ∀ v (i : Fin M), R t v i = T.blockAsg t R x0 (unpack T t v (c v i.val))

theorem hyb_before (R : Reps N σ M) (F : (Fin N → σ) → ℝ) :
    T.hyb (t.val + 1) R F =
      ∑ v : Option σ, ∑ b : Choice T t v M, mixWt T t v b * moment T t v R F b := by
  have e := T.regroup t (fun x v ι =>
    ∑ b, T.blkLaw t v b * F (T.blockAsg t R (T.decode (t.val + 1) R x ι) b))
  beta_reduce at e
  rw [T.hyb_succ_eq_block t R, e]
  refine sum_congr rfl fun v _ => ?_
  have h (x : Fin N → σ) := old_mix T t v R x F
  simp only [h, moment, insertAt, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun p _ => by ring

theorem hyb_after (R : Reps N σ M) (c : Picks T t M) (hc : Chosen T t R c)
    (F : (Fin N → σ) → ℝ) :
    T.hyb t.val R F =
      ∑ v : Option σ, (M : ℝ)⁻¹ * ∑ i ∈ range M, moment T t v R F (c v i) := by
  let d := fun v i => unpack T t v (c v i)
  have e := T.regroup t (fun x v ι => (M : ℝ)⁻¹ *
    ∑ i ∈ range M, F (T.blockAsg t R (T.decode (t.val + 1) R x ι) (d v i)))
  beta_reduce at e
  rw [T.hyb_eq_reps t R d hc, e]
  refine sum_congr rfl fun v _ => ?_
  simp only [moment, insertAt, d, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => by ring

/-- The postorder hybrid difference, decomposed over the actual parent
states. The selected sequence is fixed before F is specified. -/
theorem hyb_change (R : Reps N σ M) (c : Picks T t M) (hc : Chosen T t R c)
    (F : (Fin N → σ) → ℝ) :
    T.hyb t.val R F - T.hyb (t.val + 1) R F =
      ∑ v : Option σ, Cut.changeOf (mixWt T t v) (c v) M (moment T t v R F) := by
  rw [hyb_after T t R c hc F, hyb_before T t R F, ← sum_sub_distrib]
  rfl

def Supported (R : Reps N σ M) : Prop :=
  ∀ i, ∃ c : Picks T i M, Chosen T i R c

theorem moment_nonneg (R : Reps N σ M) {F : (Fin N → σ) → ℝ}
    (hF : ∀ x, 0 ≤ F x) (b : Choice T t y M) : 0 ≤ moment T t y R F b :=
  sum_nonneg fun p _ => mul_nonneg (T.qW_nonneg t y p) (hF _)

/-- Positive-support replacement cannot create a positive contribution
to a nonnegative test which was almost surely zero. No lower bound on
a transition or on the probability of a boundary state is needed. -/
theorem zero_step (R : Reps N σ M) (c : Picks T t M) (hc : Chosen T t R c)
    {F : (Fin N → σ) → ℝ} (hF : ∀ x, 0 ≤ F x) (hz : T.hyb (t.val + 1) R F = 0) :
    T.hyb t.val R F = 0 := by
  rw [hyb_before T t R F] at hz
  have h (v : Option σ) (b : Choice T t v M) : 0 ≤ mixWt T t v b * moment T t v R F b :=
    mul_nonneg (mixWt_pos T t v b).le (moment_nonneg T t v R hF b)
  have h₁ := (sum_eq_zero_iff_of_nonneg (fun v _ => sum_nonneg fun b _ => h v b)).mp hz
  rw [hyb_after T t R c hc F]
  refine sum_eq_zero fun v hv => ?_
  have h₂ := (sum_eq_zero_iff_of_nonneg (fun b _ => h v b)).mp (h₁ v hv)
  have he (i : ℕ) : moment T t v R F (c v i) = 0 :=
    (mul_eq_zero.mp (h₂ (c v i) (mem_univ _))).resolve_left (mixWt_pos T t v _).ne'
  simp only [he, sum_const_zero, mul_zero]

theorem zero_root (R : Reps N σ M) (hr : Supported T R)
    {F : (Fin N → σ) → ℝ} (hF : ∀ x, 0 ≤ F x) (hz : T.integral F = 0) :
    Compact.rootAvg T R F = 0 := by
  have h : ∀ k, k ≤ N → T.hyb k R F = 0 → T.hyb 0 R F = 0 := by
    intro k
    induction k with
    | zero => exact fun _ he => he
    | succ k ih =>
      intro hk he
      obtain ⟨c,hc⟩ := hr ⟨k, hk⟩
      exact ih (by omega) (zero_step T ⟨k, hk⟩ R c hc hF he)
  rw [Compact.rootAvg_eq]
  exact h N le_rfl ((T.hyb_N R F).trans hz)

/-- Every root-slot choice decodes to a configuration in the support
of the original physical law, even with repeated representatives. -/
theorem root_support (R : Reps N σ M) (hr : Supported T R)
    (u : Compact.Slots (T.front 0) M) :
    0 < T.law (T.decode 0 R x0 (Compact.fill (T.front 0) u)) := by
  let f := fun x => if T.law x = 0 then (1:ℝ) else 0
  have hf : ∀ x, 0 ≤ f x := by intro x; unfold f; split <;> norm_num
  have hz : T.integral f = 0 := by
    refine sum_eq_zero fun x _ => ?_
    by_cases h : T.law x = 0 <;> simp [f,h]
  have h := zero_root T R hr hf hz
  unfold Compact.rootAvg at h
  have hpos (i : Compact.Slots (T.front 0) M) :
      0 ≤ uw (T.front 0).card M * f (T.decode 0 R x0 (Compact.fill (T.front 0) i)) :=
    mul_nonneg uw_nonneg (hf _)
  have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ => hpos i)).mp h u (mem_univ _)
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hw : 0 < uw (T.front 0).card M := by unfold uw; positivity
  refine lt_of_le_of_ne (T.law_nonneg _) ?_
  intro he
  rw [show f (T.decode 0 R x0 (Compact.fill (T.front 0) u)) = 1 by
    exact if_pos he.symm, mul_one] at h0
  exact hw.ne' h0

end CriticalCounting.Ising.Spine.Positive
end

/-!
# A two-objective cut on a positive block of a Markov forest

Each node emits a finite set of labels. The exterior's avoidance test
can read all labels at once; its signed part need not be normalized.
The cut separates exactly the factors touching the current subtree.
No hypothesis that the touched product or its Gram has already been
evaluated is used to identify either of the two objectives.
-/

noncomputable section
open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration.Tapes.MarkovForest
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Positive

structure Exterior (Z A : Type) [Fintype Z] where
  π : Z → ℝ
  nonneg : ∀ z, 0 ≤ π z
  mass : ∑ z, π z ≤ 1
  outside : Z → ℝ
  bounded : ∀ z, |outside z| ≤ 1
  blocked : Z → Finset A

structure Tests (N K L : ℕ) (σ A : Type) where
  accept : Fin K → Factor N σ
  signed : Fin L → Factor N σ
  nonneg : ∀ k x, 0 ≤ (accept k).φ x
  emit : Fin N → σ → Finset A

variable {N M K L : ℕ} [NeZero M] {σ Z A : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype Z] [DecidableEq A] (T : MarkovForest N σ) (t : Fin N) (y : Option σ)
  (D : Tests N K L σ A) (E : Exterior Z A) (R : Reps N σ M)

def labels (x : Fin N → σ) : Finset A :=
  univ.biUnion (fun i => D.emit i (x i))

def part (r : Bool) (x : Fin N → σ) : Finset A :=
  (univ.filter fun i => T.anc t i = r).biUnion (fun i => D.emit i (x i))

theorem labels_split (x : Fin N → σ) (b : Blk N σ M) :
    labels D (T.blockAsg t R x b) =
      part T t D false x ∪ part T t D true (T.blockAsg t R x0 b) := by
  ext a
  simp only [labels, part, mem_biUnion, mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    cases h : T.anc t i with
    | false =>
      rw [T.blockAsg_of_not_anc R x b h] at hi
      exact Or.inl ⟨i,h,hi⟩
    | true =>
      right
      refine ⟨i,h,?_⟩
      rw [T.blockAsg_of_anc R x0 b h, ← T.blockAsg_of_anc R x b h]
      exact hi
  · rintro (⟨i,h,hi⟩ | ⟨i,h,hi⟩)
    · refine ⟨i,?_⟩
      rw [T.blockAsg_of_not_anc R x b h]
      exact hi
    · refine ⟨i,?_⟩
      rw [T.blockAsg_of_anc R x b h, ← T.blockAsg_of_anc R x0 b h]
      exact hi

def outsideValue (x : Fin N → σ) : ℝ :=
  ∑ z, E.π z * E.outside z * avoid (E.blocked z) (labels D x)

def factor (x : Fin N → σ) : ℝ := prodFactors D.signed x * outsideValue D E x

def observable (x : Fin N → σ) : ℝ := prodFactors D.accept x * factor D E x

theorem factor_bound (x : Fin N → σ) : |factor D E x| ≤ 1 := by
  rw [factor, abs_mul]
  refine mul_le_one₀ (abs_prodFactors_le _ _) (abs_nonneg _) ?_
  unfold outsideValue
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => ?_).trans E.mass)
  rw [abs_mul, abs_mul, abs_of_nonneg (E.nonneg z)]
  exact (mul_le_of_le_one_right (mul_nonneg (E.nonneg z) (abs_nonneg _))
    (abs_avoid_le _ _)).trans (mul_le_of_le_one_right (E.nonneg z) (E.bounded z))

theorem accept_nonneg (x : Fin N → σ) : 0 ≤ prodFactors D.accept x :=
  prod_nonneg fun i _ => D.nonneg i x

def jointCut : Cut (Prefix N σ M) Z (Choice T t y M) A where
  μ := T.qW t y
  π := E.π
  μ_nonneg := T.qW_nonneg t y
  π_nonneg := E.nonneg
  π_mass := E.mass
  H c := T.blockG D.accept t R (unpack T t y c)
  F c := T.blockG D.signed t R (unpack T t y c)
  H₀ := T.blockH D.accept t R
  F₀ := T.blockH D.signed t R
  outside := E.outside
  H_bound c p := ⟨by unfold blockG touchedProd; apply prod_nonneg; exact fun i _ => D.nonneg i _,
    (le_abs_self _).trans (T.abs_touchedProd_le D.accept t (insertAt T t y R c p))⟩
  F_bound c p := T.abs_touchedProd_le D.signed t (insertAt T t y R c p)
  H₀_bound p := ⟨by unfold blockH restProd; apply prod_nonneg; exact fun i _ => D.nonneg i _,
    (le_abs_self _).trans (T.abs_restProd_le D.accept t (T.decode (t.val+1) R p.1 p.2))⟩
  F₀_bound p := T.abs_restProd_le D.signed t (T.decode (t.val+1) R p.1 p.2)
  outside_bound := E.bounded
  blocked := E.blocked
  left p := part T t D false (T.decode (t.val + 1) R p.1 p.2)
  right c := part T t D true (T.blockAsg t R x0 (unpack T t y c))

theorem joint_mass : (jointCut T t y D E R).beta = T.condMass t y :=
  T.sum_qW (M := M) t y

theorem joint_Q : moment T t y R (prodFactors D.accept) = (jointCut T t y D E R).Q := by
  funext c
  unfold moment Cut.Q
  refine sum_congr rfl fun p _ => ?_
  rw [insertAt, T.prodFactors_split D.accept t, T.restProd_blockAsg]
  exact (mul_assoc _ _ _).symm

theorem joint_N : moment T t y R (observable D E) = (jointCut T t y D E R).N := by
  funext c
  unfold moment Cut.N
  refine sum_congr rfl fun p _ => ?_
  unfold observable factor outsideValue insertAt
  rw [T.prodFactors_split D.accept t, T.prodFactors_split D.signed t,
    T.restProd_blockAsg, T.restProd_blockAsg, labels_split]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [jointCut, blockG, blockH]
  ring

/-- A supported step of the sweep. The oracle is only queried for pairs
of feasible candidates and both objectives use the very same sequence. -/
def Step (ζ : ℝ) : Prop :=
  ∃ c : Picks T t M, Chosen T t R c ∧
    ∀ v : Option σ, ∃ φ : Choice T t v M → Choice T t v M → ℝ,
      (jointCut T t v D E R).Accurate φ ζ ∧
      IsGreedy ((jointCut T t v D E R).table φ) (mixWt T t v) (c v)

def diff (f : (Fin N → σ) → ℝ) : ℝ :=
  T.hyb t.val R f - T.hyb (t.val + 1) R f

theorem position {ζ : ℝ} (h : Step T t D E R ζ) :
    Pool.Position M ζ (diff T t R (prodFactors D.accept)) (diff T t R (observable D E)) := by
  obtain ⟨c, hc, hh⟩ := h
  let e := (Fintype.equivFin (Option σ)).symm
  let d := fun (f : (Fin N → σ) → ℝ) (v : Option σ) =>
    Cut.changeOf (mixWt T t v) (c v) M (moment T t v R f)
  have eqn (f : (Fin N → σ) → ℝ) : diff T t R f = ∑ i, d f (e i) :=
    (hyb_change T t R c hc f).trans (Equiv.sum_comp e (d f)).symm
  refine ⟨Fintype.card (Option σ), fun i => T.condMass t (e i),
    fun i => d (prodFactors D.accept) (e i), fun i => d (observable D E) (e i),
    ?_, ?_, eqn _, eqn _⟩
  · exact ((Equiv.sum_comp e (T.condMass t)).trans (T.sum_condMass t)).le
  · intro i
    obtain ⟨φ,hφ,hg⟩ := hh (e i)
    dsimp only [d]
    rw [← joint_mass T t (e i) D E R, joint_Q T t (e i) D E R, joint_N T t (e i) D E R]
    exact Pool.Joint.cut _ _ _ _ (mixWt_pos T t (e i)) (mixWt_sum T t (e i)) hφ hg

theorem telescope (f : (Fin N → σ) → ℝ) :
    Compact.rootAvg T R f - T.integral f = ∑ i : Fin N, diff T i R f := by
  let h := fun k => T.hyb k R f
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun i => h i - h (i+1)) N).symm
  rw [sum_range_sub', Compact.rootAvg_eq]
  exact congrArg (fun b => T.hyb 0 R f - b) (T.hyb_N R f).symm

/-- A simultaneous telescoping identity, rather than two unrelated
error bounds. The old law is T.integral and the new law is indexed
only by root slots. -/
theorem bucket {ζ : ℝ} (h : ∀ i, Step T i D E R ζ) :
    Pool.Bucket N M ζ
      (Compact.rootAvg T R (prodFactors D.accept) - T.integral (prodFactors D.accept))
      (Compact.rootAvg T R (observable D E) - T.integral (observable D E)) :=
  ⟨fun i => diff T i R (prodFactors D.accept), fun i => diff T i R (observable D E),
    fun i => position T i D E R (h i), telescope T R _, telescope T R _⟩

end CriticalCounting.Ising.Spine.Positive
end
