import CriticalCounting.Integration.Tapes.Binary

/-!
# The hybrid law of the upward sweep is a Markov forest

Support for the arity induction of the paragraph "Fixed-arity Markov integral" of Appendix A of
*Critical Ising and Hard-Core Counting: compact self-contained proof*:

> Sweep upward, representing each processed subtree by a leaf with at most `M` complete
> assignments per parent state. A representative decodes original positions by pointers and
> stores its prescribed parent state; decoding does not add a factor argument. … The Gram entry
> `E[g_c g_c' | y]` is a Markov integral of arity at most `r − 1`: each touched factor loses at
> least one position, and already processed siblings retain their current transition laws.

The hybrid integral `MarkovForest.hyb Tc R` of `Tapes/Hybrid.lean` (nodes `≥ Tc` replaced by
their representative lists `R`) is shown to be the integral against an honest Markov forest
`hybF T M Tc` on the same nodes and with the same parent map, over the enlarged alphabet
`Hyb σ M = σ ⊕ (Option σ × Fin M)`:

* an unprocessed node `w < Tc` keeps its kernel (states `inl s`);
* a processed node `w ≥ Tc` takes a state `inr (y, i)`: a representative index `i`, uniform on
  `Fin M`, together with the **stored parent state** `y` (the parent's state if `w` is a
  processed top, i.e. its parent is unprocessed; `none` otherwise).

`dec T Tc R z` decodes a configuration of the hybrid forest into an original configuration:
an unprocessed node reads its own state, a processed node `w` reads the representative stored at
its processed top `top Tc w`. Hence `dec … z w` reads `z` only at the single node `prox Tc w`
(`dec_congr`): decoding does not add a factor argument.

## Main results

* `hybF_law`: the law of the hybrid forest is the pushforward of `law ⊗ uniform` under the
  encoding `emb T Tc` (proved from the marginal identity `sum_law_mul_prod_ind`).
* `hybF_integral`, `hybF_integral_dec`: `(hybF T M Tc).integral (F ∘ dec T Tc R) = T.hyb Tc R F`.
* `dec_congr`: locality of decoding.

## Deviations from the paper

* The paper keeps a leaf per processed subtree and splits large branching by deterministic
  copies; here every node keeps its index and its parent, processed non-top nodes carry a
  dummy uniform index (stored parent state `none`) that is never read. This changes only the
  alphabet size (`|σ| + (|σ| + 1) M`), which is irrelevant without a cost model.
-/

open Finset Function

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.TapesGeneral

open CriticalCounting.Integration.Tapes

/-- The alphabet of the hybrid forest: an original state `inl s`, or a stored parent state
together with a representative index, `inr (y, i)`. -/
abbrev Hyb (σ : Type*) (M : ℕ) := σ ⊕ (Option σ × Fin M)

/-- Reading an original state from a hybrid state (a fixed garbage value on `inr`). -/
noncomputable def toS {σ : Type*} [Nonempty σ] {M : ℕ} : Hyb σ M → σ :=
  Sum.elim id (fun _ => Classical.arbitrary σ)

@[simp] theorem toS_inl {σ : Type*} [Nonempty σ] {M : ℕ} (s : σ) :
    (toS (Sum.inl s : Hyb σ M)) = s := rfl

section

variable {N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] {M : ℕ}

/-- The parent state stored by a processed node: the parent state if the node is a processed
top (its parent is unprocessed, or it is a root), `none` otherwise. -/
def stored (T : MarkovForest N σ) (Tc : ℕ) (w : Fin N) (y : Option σ) : Option σ :=
  if T.pidx w ≤ Tc then y else none

/-- The kernels of the hybrid forest at stage `Tc`. -/
noncomputable def hybκ (T : MarkovForest N σ) (Tc : ℕ) (w : Fin N) (y' : Option (Hyb σ M)) :
    Hyb σ M → ℝ
  | Sum.inl s => if w.val < Tc then T.κ w (y'.map toS) s else 0
  | Sum.inr p => if w.val < Tc then 0 else
      if p.1 = stored T Tc w (y'.map toS) then (M : ℝ)⁻¹ else 0

theorem hybκ_nonneg (T : MarkovForest N σ) (Tc : ℕ) (w : Fin N) (y' : Option (Hyb σ M))
    (s : Hyb σ M) : 0 ≤ hybκ T Tc w y' s := by
  cases s with
  | inl s => simp only [hybκ]; split_ifs <;> first | exact le_rfl | exact T.κ_nonneg _ _ _
  | inr p => simp only [hybκ]; split_ifs <;> first | exact le_rfl | positivity

theorem hybκ_sum [NeZero M] (T : MarkovForest N σ) (Tc : ℕ) (w : Fin N)
    (y' : Option (Hyb σ M)) : ∑ s, hybκ T Tc w y' s = 1 := by
  rw [Fintype.sum_sum_type]
  by_cases hw : w.val < Tc
  · simp only [hybκ, hw, if_true, Finset.sum_const_zero, add_zero]
    exact T.κ_sum _ _
  · simp only [hybκ, hw, if_false, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type]
    dsimp only
    have e : ∀ y : Option σ, (∑ _i : Fin M,
        (if y = stored T Tc w (y'.map toS) then (M : ℝ)⁻¹ else 0)) =
        if y = stored T Tc w (y'.map toS) then 1 else 0 := by
      intro y
      split_ifs
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne M))
      · simp
    simp only [e]
    simp

/-- **The hybrid forest at stage `Tc`**: same nodes and parents as `T`, alphabet `Hyb σ M`. -/
noncomputable def hybF (T : MarkovForest N σ) (M : ℕ) [NeZero M] (Tc : ℕ) :
    MarkovForest N (Hyb σ M) where
  par := T.par
  par_lt := T.par_lt
  κ := hybκ T Tc
  κ_nonneg := hybκ_nonneg T Tc
  κ_sum := hybκ_sum T Tc

/-- The encoding of an original configuration and an index vector as a hybrid configuration. -/
def emb (T : MarkovForest N σ) (Tc : ℕ) (x : Fin N → σ) (ι : Fin N → Fin M) :
    Fin N → Hyb σ M :=
  fun w => if w.val < Tc then Sum.inl (x w) else Sum.inr (stored T Tc w (T.pst w x), ι w)

/-- Decoding a hybrid configuration: an unprocessed node reads its own state; a processed node
reads the representative stored at its processed top. -/
noncomputable def dec (T : MarkovForest N σ) (Tc : ℕ) (R : Reps N σ M)
    (z : Fin N → Hyb σ M) : Fin N → σ :=
  fun w => if w.val < Tc then toS (z w) else
    Sum.elim (fun _ => Classical.arbitrary σ) (fun p => R (T.top Tc w) p.1 p.2 w) (z (T.top Tc w))

/-- The single hybrid node read by `dec` at `w`. -/
def prox (T : MarkovForest N σ) (Tc : ℕ) (w : Fin N) : Fin N :=
  if w.val < Tc then w else T.top Tc w

/-- **Decoding does not add a factor argument**: `dec … z w` reads `z` only at `prox Tc w`. -/
theorem dec_congr (T : MarkovForest N σ) (Tc : ℕ) (R : Reps N σ M) {z z' : Fin N → Hyb σ M}
    (w : Fin N) (h : z (prox T Tc w) = z' (prox T Tc w)) : dec T Tc R z w = dec T Tc R z' w := by
  unfold dec
  unfold prox at h
  split_ifs at h ⊢ with hw
  · rw [h]
  · rw [h]

theorem dec_emb (T : MarkovForest N σ) (Tc : ℕ) (R : Reps N σ M) (x : Fin N → σ)
    (ι : Fin N → Fin M) : dec T Tc R (emb T Tc x ι) = T.decode Tc R x ι := by
  funext w
  unfold dec emb MarkovForest.decode
  by_cases hw : w.val < Tc
  · simp [hw]
  · have ht := T.le_top (not_lt.1 hw)
    have hp := (T.mem_front.1 (T.top_mem_front (not_lt.1 hw))).2
    simp [hw, not_lt.2 ht, stored, hp]

theorem hybF_pst [NeZero M] (T : MarkovForest N σ) (Tc : ℕ) (w : Fin N)
    (z : Fin N → Hyb σ M) : (hybF T M Tc).pst w z = (T.par w).map z := rfl

/-! ### The marginal of the first `Tc` nodes -/

theorem card_filter_not_lt (Tc : ℕ) (hTc : Tc ≤ N) :
    (univ.filter (fun w : Fin N => ¬ w.val < Tc)).card = N - Tc := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
    (fun w : Fin N => w.val < Tc)
  have h2 : (univ.filter (fun w : Fin N => w.val < Tc)).card = Tc := by
    have := Fin.card_filter_val_lt (n := N) (m := Tc)
    rw [this]; omega
  rw [h2, Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- **Marginal of the first `Tc` nodes.** `P(x_w = a_w for all w < Tc) = plaw Tc a`. -/
theorem sum_law_mul_prod_ind (T : MarkovForest N σ) (Tc : ℕ) (hTc : Tc ≤ N) (a : Fin N → σ) :
    ∑ x, T.law x * ∏ w ∈ univ.filter (fun w : Fin N => w.val < Tc),
      (if x w = a w then (1 : ℝ) else 0) = T.plaw Tc a := by
  set S := univ.filter (fun w : Fin N => w.val < Tc) with hS
  set Ψ : (Fin N → σ) → ℝ := fun x => ∏ w ∈ S, (if x w = a w then (1 : ℝ) else 0) with hΨ
  have hdep : DependsOn Ψ {i : Fin N | i.val < Tc} := by
    intro x x' h
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [h w (Finset.mem_filter.1 hw).2]
  have h1 := T.integral_eq_plaw Tc hTc Ψ hdep
  have h2 : ∀ x, T.plaw Tc x * Ψ x = T.plaw Tc a * Ψ x := by
    intro x
    by_cases hx : ∀ w ∈ S, x w = a w
    · congr 1
      apply T.plaw_dependsOn Tc
      intro i hi
      exact hx i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
    · push Not at hx
      obtain ⟨w, hw, hne⟩ := hx
      have : Ψ x = 0 := Finset.prod_eq_zero hw (by simp [hne])
      rw [this, mul_zero, mul_zero]
  have h3 : ∑ x, Ψ x = (Fintype.card σ : ℝ) ^ (N - Tc) := by
    have e1 : ∀ x : Fin N → σ, Ψ x =
        ∏ w, (if w.val < Tc then (if x w = a w then (1 : ℝ) else 0) else 1) := by
      intro x
      simp only [hΨ, hS]
      rw [Finset.prod_filter]
    simp only [e1]
    rw [← Fintype.prod_sum (fun w s => if w.val < Tc then (if s = a w then (1 : ℝ) else 0)
      else 1)]
    have e2 : ∀ w : Fin N, ∑ s : σ, (if w.val < Tc then (if s = a w then (1 : ℝ) else 0) else 1)
        = if w.val < Tc then 1 else (Fintype.card σ : ℝ) := by
      intro w
      split_ifs
      · simp
      · simp
    simp only [e2]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
      card_filter_not_lt Tc hTc]
  unfold MarkovForest.integral at h1
  rw [h1]
  simp only [h2, ← Finset.mul_sum, h3]
  have hc : (Fintype.card σ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ hc, one_pow, mul_one]

/-! ### The law of the hybrid forest -/

variable [NeZero M]

theorem sum_uw_ind_emb (T : MarkovForest N σ) (Tc : ℕ) (x : Fin N → σ) (z : Fin N → Hyb σ M) :
    ∑ ι : Fin N → Fin M, MarkovForest.uw N M * (if emb T Tc x ι = z then (1 : ℝ) else 0) =
      (∏ w ∈ univ.filter (fun w : Fin N => w.val < Tc),
          (if (Sum.inl (x w) : Hyb σ M) = z w then (1 : ℝ) else 0)) *
        ∏ w ∈ univ.filter (fun w : Fin N => ¬ w.val < Tc),
          ((M : ℝ)⁻¹ * ∑ i : Fin M,
            (if (Sum.inr (stored T Tc w (T.pst w x), i) : Hyb σ M) = z w then (1 : ℝ) else 0)) := by
  have e1 : ∀ ι : Fin N → Fin M, (if emb T Tc x ι = z then (1 : ℝ) else 0) =
      (∏ w ∈ univ.filter (fun w : Fin N => w.val < Tc),
          (if (Sum.inl (x w) : Hyb σ M) = z w then (1 : ℝ) else 0)) *
        ∏ w ∈ univ.filter (fun w : Fin N => ¬ w.val < Tc),
          (if (Sum.inr (stored T Tc w (T.pst w x), ι w) : Hyb σ M) = z w then (1 : ℝ) else 0) := by
    intro ι
    have : (if emb T Tc x ι = z then (1 : ℝ) else 0) =
        ∏ w, (if emb T Tc x ι w = z w then (1 : ℝ) else 0) := by
      rw [Finset.prod_boole]
      simp [funext_iff]
    rw [this, ← Finset.prod_filter_mul_prod_filter_not univ (fun w : Fin N => w.val < Tc)]
    congr 1
    · refine Finset.prod_congr rfl fun w hw => ?_
      simp [emb, (Finset.mem_filter.1 hw).2]
    · refine Finset.prod_congr rfl fun w hw => ?_
      simp [emb, (Finset.mem_filter.1 hw).2]
  simp only [e1]
  have h := sum_uw_prod (N := N) (M := M) (univ.filter (fun w : Fin N => ¬ w.val < Tc))
    (fun w i => if (Sum.inr (stored T Tc w (T.pst w x), i) : Hyb σ M) = z w then (1 : ℝ) else 0)
  beta_reduce at h
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ι _ => by ring

/-- **The hybrid forest is the pushforward of `law ⊗ uniform` under `emb`.** -/
theorem hybF_law (T : MarkovForest N σ) (Tc : ℕ) (hTc : Tc ≤ N) (z : Fin N → Hyb σ M) :
    (hybF T M Tc).law z =
      ∑ x, T.law x * ∑ ι : Fin N → Fin M,
        MarkovForest.uw N M * (if emb T Tc x ι = z then (1 : ℝ) else 0) := by
  set S := univ.filter (fun w : Fin N => w.val < Tc) with hS
  set Sc := univ.filter (fun w : Fin N => ¬ w.val < Tc) with hSc
  -- the two halves of the hybrid law
  set Plt := ∏ w ∈ S, hybκ T Tc w ((T.par w).map z) (z w) with hPlt
  set Pge := ∏ w ∈ Sc, hybκ T Tc w ((T.par w).map z) (z w) with hPge
  have hlaw : (hybF T M Tc).law z = Plt * Pge := by
    unfold MarkovForest.law
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun w : Fin N => w.val < Tc)]
    rfl
  simp only [sum_uw_ind_emb]
  set A : (Fin N → σ) → ℝ := fun x => ∏ w ∈ S,
    (if (Sum.inl (x w) : Hyb σ M) = z w then (1 : ℝ) else 0) with hA
  -- the processed part does not depend on `x` once `x` matches `z` below `Tc`
  have hB : ∀ x, A x * ∏ w ∈ Sc, ((M : ℝ)⁻¹ * ∑ i : Fin M,
      (if (Sum.inr (stored T Tc w (T.pst w x), i) : Hyb σ M) = z w then (1 : ℝ) else 0)) =
      A x * Pge := by
    intro x
    by_cases hx : ∀ w ∈ S, z w = Sum.inl (x w)
    · congr 1
      refine Finset.prod_congr rfl fun w hw => ?_
      have hw' : ¬ w.val < Tc := (Finset.mem_filter.1 hw).2
      have hst : stored T Tc w (T.pst w x) = stored T Tc w (((T.par w).map z).map toS) := by
        unfold stored
        split_ifs with hp
        · rw [Option.map_map]
          unfold MarkovForest.pst
          cases hpw : T.par w with
          | none => rfl
          | some p =>
            have hpt : p.val < Tc := by
              have := T.pidx_of_par hpw; omega
            simp [hx p (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpt⟩)]
        · rfl
      cases hzw : z w with
      | inl s => simp [hybκ, hw']
      | inr p =>
        obtain ⟨y, i0⟩ := p
        simp only [hybκ, hw', if_false, Sum.inr.injEq, Prod.mk.injEq, ← hst]
        by_cases hy : stored T Tc w (T.pst w x) = y
        · subst hy; simp
        · simp [hy, Ne.symm hy]
    · push Not at hx
      obtain ⟨w, hw, hne⟩ := hx
      have : A x = 0 := Finset.prod_eq_zero hw (by simp [Ne.symm hne])
      rw [this, zero_mul, zero_mul]
  have hmarg : ∑ x, T.law x * A x = Plt := by
    by_cases hz : ∀ w ∈ S, z w = Sum.inl (toS (z w))
    · have e1 : ∀ x, A x = ∏ w ∈ S, (if x w = toS (z w) then (1 : ℝ) else 0) := by
        intro x
        refine Finset.prod_congr rfl fun w hw => ?_
        obtain ⟨s, hs⟩ : ∃ s, z w = Sum.inl s := ⟨_, hz w hw⟩
        rw [hs, toS_inl]
        by_cases h : x w = s <;> simp [h]
      simp only [e1]
      rw [sum_law_mul_prod_ind T Tc hTc (fun w => toS (z w))]
      unfold MarkovForest.plaw
      refine Finset.prod_congr rfl fun w hw => ?_
      have hw' : w.val < Tc := (Finset.mem_filter.1 hw).2
      rw [hz w hw]
      simp only [hybκ, hw', if_true, Option.map_map]
      rfl
    · push Not at hz
      obtain ⟨w, hw, hne⟩ := hz
      have hw' : w.val < Tc := (Finset.mem_filter.1 hw).2
      obtain ⟨p, hp⟩ : ∃ p, z w = Sum.inr p := by
        cases hzw : z w with
        | inl s => rw [hzw] at hne; exact absurd rfl hne
        | inr p => exact ⟨p, rfl⟩
      have hA0 : ∀ x, A x = 0 := fun x => Finset.prod_eq_zero hw (by simp [hp])
      have hP0 : Plt = 0 := Finset.prod_eq_zero hw (by simp [hp, hybκ, hw'])
      simp [hA0, hP0]
  rw [hlaw]
  calc Plt * Pge = (∑ x, T.law x * A x) * Pge := by rw [hmarg]
    _ = ∑ x, T.law x * (A x * Pge) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := Finset.sum_congr rfl fun x _ => by rw [← hB x]

/-- **Integrals against the hybrid forest.** -/
theorem hybF_integral (T : MarkovForest N σ) (Tc : ℕ) (hTc : Tc ≤ N)
    (G : (Fin N → Hyb σ M) → ℝ) :
    (hybF T M Tc).integral G =
      ∑ x, T.law x * ∑ ι : Fin N → Fin M, MarkovForest.uw N M * G (emb T Tc x ι) := by
  unfold MarkovForest.integral
  simp only [hybF_law T Tc hTc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have : ∀ z, T.law x * (MarkovForest.uw N M * (if emb T Tc x ι = z then (1 : ℝ) else 0)) * G z
      = if emb T Tc x ι = z then T.law x * (MarkovForest.uw N M * G z) else 0 := by
    intro z; split_ifs <;> simp [mul_assoc]
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **The hybrid integral is a Markov integral.** For `Tc ≤ N`,
`(hybF T M Tc).integral (F ∘ dec T Tc R) = T.hyb Tc R F`. -/
theorem hybF_integral_dec (T : MarkovForest N σ) (Tc : ℕ) (hTc : Tc ≤ N) (R : Reps N σ M)
    (F : (Fin N → σ) → ℝ) :
    (hybF T M Tc).integral (fun z => F (dec T Tc R z)) = T.hyb Tc R F := by
  rw [hybF_integral T Tc hTc]
  unfold MarkovForest.hyb
  simp only [dec_emb]

end

end CriticalCounting.Integration.TapesGeneral
