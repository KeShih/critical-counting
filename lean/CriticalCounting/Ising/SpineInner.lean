import CriticalCounting.Ising.SpineSiblings

/-!
# Conditional child expectations at a fixed parent allocation

The row is an expectation against the locally normalized retained law.
Conditioning keeps the entire batch vector and the inherited obstacle.
Only then can the law of a list of child trees be integrated child by child.
The identity includes repeated sites, empty children, dropped rows, and
slots that close without launching. These finite sums specify the exact
end of a replacement argument; no enumeration algorithm is claimed.

Integration notes (review). Scope (review 2026-12-13). This module is an exact-law specification identity. No chain, pool, test or compression appears. target s x D = Σ_T law·signal(x,D) T is the retained signed observation at order k = 0 (the order sign (−1)^{nodes s} must be reattached) with an inherited blocked set D. target_root identifies D = ∅ with Retain.mean, target_dead covers b s x = 0, and abs_target gives |target| ≤ 1 under Down, Capped and |t| ≤ w. conditional is exact Fubini at a fixed parent count vector rs, under length(rs) = length(vs) and Σrs = arity s: the child-law-weighted signed test over unmaskedSet equals ∏_j target(topAt s j, schedule D vs rs)_j. Masks between children enter only through the schedule's inherited sets (no sibling masking). response_eq adds the root block. profile_pre (orientation, Down/Capped for capLaw, 0 < b s x) writes pre·target as ξ·2^B·Σ_C weights·walk(…)(response …). Here walk is the analytic batch walk of SpineMoves (cf. SpinePhysicalSigned.walk_readout), not an integral against Micro.physical. Substituting response_eq inside walk, which needs a walk congruence on count vectors of the right length and sum, is not stated. target is a natural exact profile for Post.postorder (UnitBound by abs_target), and treeValue of SpineRealization is the π·outside mixture of signal(x, blocked_z). Neither link is stated. The module closes no recorded open item. Supported/hcopy, hm, pool support, the law-side identity (integrating graphTests against Micro.physical to recover SignedRow.suffix/J_n; this module gives only the exact-law side) and the Pool.Hybrid witnesses of SpineLayer.canonical_query / SpineAnalytic.canonical_analytic all remain open. Overlap: at D = ∅ the content parallels SignedRow.signed_pre/suffix in one-level recursive form, and SpineSiblings supplies the pointwise factorization. No enumeration or cost statement is made; this project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-inner (sha256 38962918...); rechecked here.
-/

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Inner
open AncestorMask WeightedMultigraph Device Retain Moves Siblings Bundle Proposal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (W : Finset V)
    (L : Local V E) (b : PlaneShape → V → ℝ) (w : E → ℝ)

def target (s : PlaneShape) (x : V) (D : Finset V) : ℝ :=
  ∑ T ∈ candidates H ord W x s, law H ord W L b s x T * signal H ord w (x,D) T

theorem target_root (s : PlaneShape) (x : V) :
    target H ord W L b w s x ∅ = mean H ord W L b w s x := by
  simp [target, signal, avoid, mean]

theorem target_dead (s : PlaneShape) (x : V) (D : Finset V) (hx : b s x = 0) :
    target H ord W L b w s x D = 0 := by
  simp [target, law, hx]

theorem abs_target {ξ : ℝ} (hd : Down H ord W L b) (hL : Capped L ξ w)
    (hw : ∀ e, |H.t e| ≤ w e) (s : PlaneShape) (x : V) (D : Finset V) :
    |target H ord W L b w s x D| ≤ 1 := by
  have h := normalized hd hL s x
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (s := candidates H ord W x s) (g := law H ord W L b s x) ?_).trans ?_)
  · intro T ht
    rw [abs_mul, abs_of_nonneg (h.1 T ht)]
    exact mul_le_of_le_one_right (h.1 T ht) (abs_signal H ord w hw _ _)
  · rw [h.2.1]
    split <;> simp

def combine : PlaneShape → List (V × Finset V) → ℝ
  | .nil, _ => 1
  | .branch _ _, [] => 0
  | .branch a t, y :: ys => target H ord W L b w a y.1 y.2 * combine t ys

theorem combine_ofFn (s : PlaneShape) (f : Fin (arity s) → V × Finset V) :
    combine H ord W L b w s (List.ofFn f) =
      ∏ j, target H ord W L b w (topAt s j.val) (f j).1 (f j).2 := by
  induction s with
  | nil =>
    rw [combine]
    exact (Fin.prod_univ_zero (fun j => target H ord W L b w (topAt .nil j.val)
      (f j).1 (f j).2)).symm
  | branch a t _ ih =>
    let h : Fin (arity t+1) → V × Finset V := f
    change combine H ord W L b w (.branch a t) (List.ofFn h) =
      ∏ j : Fin (arity t+1), target H ord W L b w (topAt (.branch a t) j.val)
        (h j).1 (h j).2
    rw [List.ofFn_succ, combine, Fin.prod_univ_succ, ih]
    rfl

def exactAt (s : PlaneShape) (D : Finset V) (vs : List V) (rs : List ℕ) : ℝ :=
  ∑ F ∈ unmaskedSet H ord W s vs,
    (if rs = batches F then 1 else 0) * (SignedRow.childLaw H ord W L b vs F *
      evaluate H ord w (schedule D vs (batches F)) (parts F))

theorem zero_ne_bump (rs cs : List ℕ) : 0 :: rs ≠ bump cs := by
  cases cs <;> simp [bump]

theorem cons_bump (r : ℕ) (rs cs : List ℕ) (hn : cs ≠ []) :
    ((r+1)::rs = bump cs) ↔ r::rs = cs := by
  cases cs with
  | nil => contradiction
  | cons c cs => simp [bump]

/-- At each launch the shape index advances once. The obstacle advances
only on a skip. The cap and the parent gate are outside this identity. -/
theorem conditional (s : PlaneShape) (D : Finset V) (vs : List V) (rs : List ℕ)
    (hl : rs.length = vs.length) (hs : rs.sum = arity s) :
    exactAt H ord W L b w s D vs rs = combine H ord W L b w s (schedule D vs rs) := by
  induction s generalizing D vs rs with
  | nil =>
    induction vs generalizing D rs with
    | nil =>
      cases rs with
      | cons => simp at hl
      | nil =>
        rw [exactAt, unmaskedSet_nil_nil, sum_singleton]
        simp [batches, SignedRow.childLaw, schedule, evaluate, combine]
    | cons v vs ih =>
      cases rs with
      | nil => simp at hl
      | cons r rs =>
        rw [List.sum_cons, arity] at hs
        obtain rfl : r = 0 := by omega
        rw [exactAt, unmaskedSet_nil_cons, sum_image (fun _ _ _ _ h => CycleForest.skip.inj h)]
        simpa only [exactAt, batches, SignedRow.childLaw, parts, schedule, List.replicate_zero,
          List.nil_append, List.cons.injEq, true_and] using
          ih (insert v D) rs (by simpa using hl) (by rw [arity]; omega)
  | branch a t _ iht =>
    induction vs generalizing D rs with
    | nil =>
      cases rs <;> simp [arity] at hl hs
    | cons v vs ih =>
      cases rs with
      | nil => simp at hl
      | cons r rs =>
        rw [List.sum_cons, arity] at hs
        rw [exactAt, heads]
        cases r with
        | zero =>
          rw [← add_zero (combine H ord W L b w (.branch a t) (schedule D (v::vs) (0::rs)))]
          apply congrArg₂ (· + ·)
          · simpa only [exactAt, batches, SignedRow.childLaw, parts, schedule, List.replicate_zero,
              List.nil_append, List.cons.injEq, true_and] using
              ih (insert v D) rs (by simpa using hl) (by rw [arity]; omega)
          · refine sum_eq_zero fun _ _ => sum_eq_zero fun F _ => ?_
            rw [batches, if_neg (zero_ne_bump rs (batches F)), zero_mul]
        | succ r =>
          have htail : (r::rs).sum = arity t := by rw [List.sum_cons]; omega
          have hhead : schedule D (v::vs) ((r+1)::rs) =
              (v,D) :: schedule D (v::vs) (r::rs) := schedule_bump D v vs (r::rs) (by simp)
          rw [sum_eq_zero (fun F _ => by simp [batches]), zero_add, hhead, combine, target,
            ← iht D (v::vs) (r::rs) hl htail, exactAt, sum_mul]
          refine sum_congr rfl fun T hT => ?_
          rw [mul_sum]
          refine sum_congr rfl fun F hF => ?_
          have hne : batches F ≠ [] := by
            intro h
            have hlen := batches_length ((mem_unmaskedSet H ord W t (v::vs) F).mp hF).1
            simp [h] at hlen
          have hi : (if (r+1)::rs = bump (batches F) then (1:ℝ) else 0) =
              (if r::rs = batches F then 1 else 0) := by
            have he := cons_bump r rs (batches F) hne
            by_cases hy : r::rs = batches F
            · rw [if_pos (he.mpr hy), if_pos hy]
            · rw [if_neg (mt he.mp hy), if_neg hy]
          rw [batches, hi, schedule_bump D v vs _ hne, parts, evaluate,
            SignedRow.childLaw, ((mem_candidates H ord).mp hT).2]
          ring

def response (s : PlaneShape) (x : V) (D : Finset V) (vs : List V) (rs : List ℕ) : ℝ :=
  ∑ F ∈ unmaskedSet H ord W s vs, (if rs = batches F then 1 else 0) *
    (avoid D (insert x vs.toFinset) * (SignedRow.childLaw H ord W L b vs F *
      evaluate H ord w (schedule (insert x D) vs (batches F)) (parts F)))

theorem response_eq (s : PlaneShape) (x : V) (D : Finset V) (vs : List V) (rs : List ℕ)
    (hl : rs.length = vs.length) (hs : rs.sum = arity s) :
    response H ord W L b w s x D vs rs = avoid D (insert x vs.toFinset) *
      combine H ord W L b w s (schedule (insert x D) vs rs) := by
  rw [response, ← conditional H ord W L b w s (insert x D) vs rs hl hs, exactAt, mul_sum]
  exact sum_congr rfl fun F _ => mul_left_comm _ _ _

variable {H ord W b w} {ξ : ℝ} {B : ℕ} {s : PlaneShape} {x : V}

/-- This is the full retained expectation with an arbitrary exterior mask,
not its unconditioned value and not a product of sibling marginals. -/
theorem profile_pre (ho : H.IsOrientation ord)
    (hd : Down H ord W (capLaw ord b w ξ B) b)
    (hL : Capped (capLaw ord b w ξ B) ξ w) (hb : 0 < b s x) (D : Finset V) :
    pre H ord W (capLaw ord b w ξ B) b s x *
      target H ord W (capLaw ord b w ξ B) b w s x D =
    ξ * 2^B * ∑ C ∈ H.polymersThrough x W, (∏ e ∈ C, w e) *
      ((∏ e ∈ C, H.t e / w e) * walk (arity s) B (table b s) (ord x C)
        (Batch.encode (arity s) B 0 0)
        (response H ord W (capLaw ord b w ξ B) b w s x D (ord x C))) := by
  rw [target, candidates, sum_sigma, mul_sum, mul_sum]
  refine sum_congr rfl fun C hc => ?_
  unfold response
  rw [Physical.walk_table x (arity s) B (table b s) (ord x C)
    (unmaskedSet H ord W s (ord x C)) batches _
    (fun F hF => batches_length ((mem_unmaskedSet H ord W s (ord x C) F).mp hF).1),
    mul_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun F hF => ?_
  have hT : (⟨C,F⟩ : Retain.Tree E) ∈ candidates H ord W x s := by
    rw [candidates]
    exact mem_sigma.mpr ⟨hc,hF⟩
  rw [← mul_assoc, SignedRow.paid_mass hd hL hb hT,
    tree_product H ord w ho x ⟨C,F⟩ ((mem_candidates H ord).mp hT).1.2.1]
  ring

end CriticalCounting.Ising.Spine.Inner
