import CriticalCounting.Ising.SpineBatch
import CriticalCounting.Ising.Device.Propagation
import CriticalCounting.Ising.Stability.Trees

/-!
# Validity and local loss for the actual Bernoulli-capped law

Neither the full-table upper bound nor a positive lower bound for a
retained row is assumed. A shape only consults its immediate children.
The loss in the resulting local bound is DISCOUNTED. Dividing by
ξ^(s.nodes+1) would introduce an order-dependent loss.

The last section uses arbitrary subsets of the oriented-word families.
Equality of omitted polymer and selected-word masses is a separate input.

Integration notes (review). Review note (2026-12-13). cap_valid derives the Valid premises of capped_query from a PolymerSupersolution and Down by strong induction on s.nodes: table b s reads only direct children, b ≤ pre ≤ ξ·compHat b, and place_le_invProd. With capped_of_down, this discharges SpineBatch major (i), modulo the PolymerSupersolution itself, which remains an unproved stability input. cap_dominated and restore_loss make m = restoreMass ξ b a Dominated table whose discounted local loss is exactly ξ·compHat b − b. For s ∈ layer k, restoreMass ξ b s x is the ξ^-(k+1) b s x appearing in capped_query's bias term. cap_local_norm bounds the walk norm of that discounted loss by (N+1)·2^-B. It is conditional on the polymer supersolution hS on the port expansion, on M S ≤ 1/8 for the same S (hM), on the rounding premise hr (precision tied to the cap 2^-B), and on hpush, the unproved identity between polymer-side and selected-word omitted masses. The bias term of capped_query is still NOT bounded here. The existing Device.DeficitPropagation needs a uniform undiscounted loss at all shapes, which restoreMass does not satisfy. The norm-level, order-truncated propagation lemma proposed in the handoff note Propagation.txt (deficit_of_local_norm) is not implemented. PolymerLossProp for the port walk norm, the layer summation over ≤ 4^k shapes, and the enlarged bit count B = bits + ⌈log₂ j⌉ are open as well. "Actual" refers to the exact real-valued local functional capLaw and the walk norm propChain.M. Nothing here is a sampler, a stochastic kernel, or a statement about computational cost.

Update: on the canonical port model, `hpush` is discharged and the local bound is propagated to the bias term in `SpineLayer.lean` (`canonical_local`, `canonical_propagated`, `cap_layer_bias`, `canonical_query`), conditionally on the stability inputs hS/hM/hL and the rounding premises hd/hr.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-cap (sha256 e32e7af5...); rechecked here.
-/

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Retain
open WeightedMultigraph AncestorMask PlaneShape Device Proposal

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {ord : V → Finset E → List V} {H : WeightedMultigraph V E} {W : Finset V}
  {ξ : ℝ} {w : E → ℝ} {B : ℕ} {b : PlaneShape → V → ℝ} {T : V → ℝ}

/-- Every nonzero batch-table entry reads one direct child. This is
independent of whether two occurrences have the same child shape. -/
theorem table_source (b : PlaneShape → V → ℝ) (s : PlaneShape) (v : V) (i : ℕ) :
    table b s v i = 0 ∨ ∃ a ∈ tops s, table b s v i = b a v := by
  induction s generalizing i with
  | nil => exact Or.inl (by rw [table])
  | branch a t _ ih =>
    cases i with
    | zero => exact Or.inr ⟨a, by simp [tops], by rw [table]⟩
    | succ j =>
      rw [table]
      rcases ih j with h | ⟨u, hu, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, by rw [tops]; exact List.mem_cons_of_mem _ hu, he⟩

theorem table_valid_strict (ht : ∀ v, 0 ≤ T v ∧ T v ≤ 1/8)
    (s : PlaneShape) (hb : ∀ a : PlaneShape, a.nodes < s.nodes → ∀ v, 0 ≤ b a v ∧ b a v ≤ T v)
    (v : V) : Batch.Valid (table b s v) (T v) := by
  refine ⟨(ht v).2, fun i => ?_⟩
  rcases table_source b s v i with hz | ⟨a, ha, he⟩
  · rw [hz]; exact ⟨le_rfl, (ht v).1⟩
  · rw [he]; exact hb a (nodes_lt_of_mem_tops ha) v

lemma doneCount_unit (m i : ℕ) : 0 ≤ doneCount m i ∧ doneCount m i ≤ 1 := by
  unfold doneCount
  split_ifs <;> norm_num

/-- No sign or positive mass assumption on a *row* appears here. -/
theorem cap_pre_le (hw : ∀ e, 0 ≤ w e) (hξ : 0 ≤ ξ) (s : PlaneShape) (x : V)
    (hv : ∀ v, Batch.Valid (table b s v) (T v)) :
    pre H ord W (capLaw ord b w ξ B) b s x ≤ ξ * compHat H ord W w b s x := by
  rw [← sub_nonneg, pre_omitted]
  refine sum_nonneg fun C _ => mul_nonneg (mul_nonneg hξ (prod_nonneg fun e _ => hw e)) ?_
  exact (Batch.omitted_bound (xs := ord x C) (fun v _ => hv v)
    (arity s) B (doneCount_unit (arity s))).1

/-- Downward rounding and the super-solution suffice for all child tables.
At s we use only the strict smaller-shape induction hypotheses. -/
theorem cap_valid (hw : ∀ e, 0 ≤ w e) (hξ : 0 ≤ ξ)
    (hS : PolymerSupersolution H ord W w ξ T)
    (hd : Down H ord W (capLaw ord b w ξ B) b) :
    ∀ s x, 0 ≤ b s x ∧ b s x ≤ T x := by
  have ht : ∀ v, 0 ≤ T v ∧ T v < 1 := fun v => ⟨(hS.1 v).1, by linarith [(hS.1 v).2]⟩
  intro s
  induction h : s.nodes using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro x
    have hl : ∀ a : PlaneShape, a.nodes < s.nodes → ∀ v, 0 ≤ b a v ∧ b a v ≤ T v :=
      fun a ha v => ih a.nodes (h ▸ ha) a rfl v
    have hv := table_valid_strict hS.1 s hl
    refine ⟨(hd s x).1, (hd s x).2.trans ((cap_pre_le hw hξ s x hv).trans ?_)⟩
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hξ) (hS.2 x)
    unfold compHat
    refine sum_le_sum fun C _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun e _ => hw e)
    simpa only [one_pow, one_mul] using
      place_le_invProd ht (ξ := 1) zero_le_one (fun a v => (hd a v).1) s
        (fun a ha v => by simpa only [one_pow, one_mul] using (hl a ha v).2) (ord x C)

theorem capped_of_down (hw : ∀ e, 0 ≤ w e) (hξ : 0 ≤ ξ)
    (hS : PolymerSupersolution H ord W w ξ T)
    (hd : Down H ord W (capLaw ord b w ξ B) b) :
    Capped (capLaw ord b w ξ B) ξ w :=
  capLaw_capped hS.1 (cap_valid hw hξ hS hd) hw hξ

/-- Undiscounted retained *mass*. No replacement of the conditional law
by the uniformly thinned law of Device is made. -/
def restoreMass (ξ : ℝ) (b : PlaneShape → V → ℝ) (s : PlaneShape) (x : V) : ℝ :=
  (ξ⁻¹) ^ (s.nodes + 1) * b s x

theorem restore_place (ξ : ℝ) (b : PlaneShape → V → ℝ) (s : PlaneShape) (vs : List V) :
    place (restoreMass ξ b) s vs = (ξ⁻¹) ^ s.nodes * place b s vs := by
  induction s generalizing vs with
  | nil => simp [place_nil, PlaneShape.nodes]
  | branch a t _ ih =>
    induction vs with
    | nil => rw [place_branch_nil, place_branch_nil, mul_zero]
    | cons v vs ihs =>
      rw [place_branch_cons, place_branch_cons, ihs, ih, restoreMass]
      simp only [PlaneShape.nodes]
      ring

theorem restore_comp (H : WeightedMultigraph V E) (ord : V → Finset E → List V)
    (W : Finset V) (w : E → ℝ) (ξ : ℝ) (b : PlaneShape → V → ℝ) (s : PlaneShape) (x : V) :
    compHat H ord W w (restoreMass ξ b) s x = (ξ⁻¹) ^ s.nodes * compHat H ord W w b s x := by
  rw [compHat, compHat, mul_sum]
  refine sum_congr rfl fun C _ => ?_
  rw [restore_place, mul_left_comm]

theorem restore_loss (hξ : 0 < ξ) (s : PlaneShape) (x : V) :
    ξ ^ (s.nodes + 1) * (compHat H ord W w (restoreMass ξ b) s x - restoreMass ξ b s x) =
      ξ * compHat H ord W w b s x - b s x := by
  have hp : ξ ^ (s.nodes + 1) * (ξ⁻¹) ^ s.nodes = ξ := by
    rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hξ.ne', one_pow, mul_one]
  have hq : ξ ^ (s.nodes + 1) * (ξ⁻¹) ^ (s.nodes + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hξ.ne', one_pow]
  rw [restore_comp, restoreMass, mul_sub, ← mul_assoc, hp, ← mul_assoc, hq, one_mul]

theorem cap_dominated (hw : ∀ e, 0 ≤ w e) (hξ : 0 < ξ)
    (hS : PolymerSupersolution H ord W w ξ T)
    (hd : Down H ord W (capLaw ord b w ξ B) b) :
    Dominated H ord W w (restoreMass ξ b) := by
  intro s x
  have hv := table_valid hS.1 (cap_valid hw hξ.le hS hd) s
  refine ⟨mul_nonneg (by positivity) (hd s x).1, ?_⟩
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left (pow_pos hξ (s.nodes+1)), restore_loss hξ]
  exact sub_nonneg.mpr ((hd s x).2.trans (cap_pre_le hw hξ.le s x hv))

section PortLoss
open WalkNorm WalkNorm.Loss WalkNorm.RetainedBudget

variable {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ))
variable {S : (V × Fin Δ) → ℝ} {z : PlaneShape → (V × Fin Δ) → ℝ}
  {order : (V × Fin Δ) → Finset ((V × Fin (Δ-1)) ⊕ E) → List (V × Fin Δ)}
  {ω : ((V × Fin (Δ-1)) ⊕ E) → ℝ}

/-- The row ignores the final return head. In particular it has no
charged dummy-site counter transitions. -/
def wordMiss (s : PlaneShape) (B : ℕ) (z : PlaneShape → (V × Fin Δ) → ℝ) (c : List (XDart V E Δ)) : ℝ :=
  Batch.omitted (arity s) B (table z s) (doneCount (arity s)) (Stability.sites G pf ps c)

theorem wordMiss_bound (s : PlaneShape) (B : ℕ)
    (hv : ∀ v, Batch.Valid (table z s v) (S v)) (c : List (XDart V E Δ)) :
    0 ≤ wordMiss G pf ps s B z c ∧
    wordMiss G pf ps s B z c ≤ 1 / 2^B *
      Real.exp (((Stability.sites G pf ps c).map fun v => 4 * S v).sum) :=
  Batch.omitted_exp (xs := Stability.sites G pf ps c) (fun v _ => hv v)
    (arity s) B (doneCount_unit (arity s))

/-- Restore the last-head contribution by nonnegativity; the extra
constant exp(1) is already allowed by the common tilt interface. -/
theorem wordMiss_tilted (s : PlaneShape) (B : ℕ)
    (hv : ∀ v, Batch.Valid (table z s v) (S v)) :
    Tilted G pf ps U S B (fun _ => wordMiss G pf ps s B z) := by
  apply tilted_of_bernoulli
  intro x c hc
  refine (wordMiss_bound G pf ps s B hv c).2.trans ?_
  rw [Stability.load_eq_sites G pf ps U hc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (hv x).nonneg))) (by positivity)

/-- Selected canonical words need only be a subset of the orientation
set, since omitted weights are nonnegative. There is no factor of two. -/
theorem selected_overflow (hΔ : 2 ≤ Δ) (hξ : 0 ≤ ξ) (s : PlaneShape) (B : ℕ)
    (hv : ∀ v, Batch.Valid (table z s v) (S v)) (x : (V × Fin Δ)) {picked : Finset (List (XDart V E Δ))}
    (hp : picked ⊆ OCyc G pf ps U x)
    (hpush : (∑ C ∈ (G.expand Δ pf ps).polymersThrough x U, (∏ e ∈ C, ω e) *
          Batch.omitted (arity s) B (table z s) (doneCount (arity s)) (order x C)) =
        ∑ c ∈ picked, wordWeight c * wordMiss G pf ps s B z c) :
    ξ * compHat (G.expand Δ pf ps) order U ω z s x - pre (G.expand Δ pf ps) order U (capLaw order z ω ξ B) z s x ≤
      RetainedBudget.overflow G pf ps U ξ (fun _ => wordMiss G pf ps s B z) x := by
  rw [pre_omitted, RetainedBudget.overflow]
  calc _ = ξ * (∑ C ∈ (G.expand Δ pf ps).polymersThrough x U, (∏ e ∈ C, ω e) *
          Batch.omitted (arity s) B (table z s) (doneCount (arity s)) (order x C)) := by
            rw [mul_sum]
            exact sum_congr rfl fun C _ => mul_assoc _ _ _
    _ ≤ _ := by
      rw [hpush]
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hp ?_) hξ
      exact fun c _ _ => mul_nonneg (wordWeight_nonneg hΔ c) (wordMiss_bound G pf ps s B hv c).1

/-- One discounted local loss against the *actual* walk norm, including
both the cap and the final downward rounding. This is the input needed
by the discounted form of the propagation argument. -/
theorem cap_local_norm (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
    (hΔ3 : 3 ≤ Δ) (hξ : 0 < ξ) (hsmall : 2 * ξ * constWalk Δ ≤ 1 / 64)
    (hω : ∀ e, 0 ≤ ω e) (hS : PolymerSupersolution (G.expand Δ pf ps) order U ω ξ S)
    (hM : (propChain G pf ps hΔ hinj U).M S ≤ 1 / 8)
    (hd : Down (G.expand Δ pf ps) order U (capLaw order z ω ξ B) z) (s : PlaneShape)
    (hr : ∀ x, pre (G.expand Δ pf ps) order U (capLaw order z ω ξ B) z s x - z s x ≤ 1 / 2^B)
    (picked : (V × Fin Δ) → Finset (List (XDart V E Δ))) (hp : ∀ x, picked x ⊆ OCyc G pf ps U x)
    (hpush : ∀ x, (∑ C ∈ (G.expand Δ pf ps).polymersThrough x U, (∏ e ∈ C, ω e) *
          Batch.omitted (arity s) B (table z s) (doneCount (arity s)) (order x C)) =
        ∑ c ∈ picked x, wordWeight c * wordMiss G pf ps s B z c) :
    (propChain G pf ps hΔ hinj U).M (fun x =>
      ξ ^ (s.nodes + 1) * (compHat (G.expand Δ pf ps) order U ω (restoreMass ξ z) s x - restoreMass ξ z s x)) ≤
        ((Fintype.card (V × Fin Δ) : ℝ)+1) * (1 / 2^B) := by
  have hv := table_valid hS.1 (cap_valid hω hξ.le hS hd) s
  have ho := wordMiss_tilted G pf ps U s B hv
  have hc := charge_budget G pf ps hΔ hinj U hΔ3 hξ.le hsmall B S (fun v => (hS.1 v).1) hM
  refine le_trans ?_ hc
  let K := propChain G pf ps hΔ hinj U
  refine (K.M_le_mul (charge_nonneg G pf ps hΔ U hξ.le B S) zero_le_one ?_).trans_eq
    (one_mul _)
  intro x
  have hl := (selected_overflow G pf ps U hΔ hξ.le s B hv x (hp x) (hpush x)).trans
    (overflow_le_tilt G pf ps hΔ U hξ.le B S _ ho x)
  rw [one_mul, restore_loss hξ, RetainedBudget.charge]
  linarith only [hl, hr x]

end PortLoss
end CriticalCounting.Ising.Spine.Retain

