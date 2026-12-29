import CriticalCounting.Ising.WalkNorm.Epoch

/-!
# First-return charges are paid by one epoch

Part of step (iv) of the proof of the walk-norm estimate (3) (Section 1.3 of *Critical Ising and
Hard-Core Counting: compact self-contained proof*):

> Following a rooted oriented cycle specifies a first repeat from `x`, so different oriented
> choices are disjoint. If its other vertices avoid the older prefix, it specifies a first global
> repeat with earlier occurrence `x`, which can be charged only once. [...] The initial root is
> handled by its disjoint rooted first-return events.

For an abstract killed walk (`Chain`): to every alive history `fs` attach a finite family `Γ fs`
of nonempty words `c` that return to the current vertex and whose other vertices avoid the whole
history (so `fs ++ c` ends exactly at the first repeat of the walk, with earlier occurrence the
current vertex).  Then the probabilities of the extended histories, weighted by the exponential of
the `R`-sum of the epoch, add up to at most the exponential moment of one epoch
(`firstReturn_le`).  The proof is the injectivity of `(fs, c) ↦ fs ++ c`: the history `fs` is
recovered as the prefix ending at the (unique) earlier occurrence of the repeated vertex.

No deviation from the paper's argument; it is stated for an arbitrary chain.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Ising.WalkNorm

/-- Summation over a set injected into a larger set with a nonnegative dominating summand. -/
lemma sum_le_sum_of_injOn' {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (T : Finset κ)
    (φ : ι → κ) (hφ : Set.InjOn φ S) (hST : ∀ i ∈ S, φ i ∈ T) (g : ι → ℝ) (h : κ → ℝ)
    (hgh : ∀ i ∈ S, g i ≤ h (φ i)) (h0 : ∀ k ∈ T, 0 ≤ h k) : ∑ i ∈ S, g i ≤ ∑ k ∈ T, h k := by
  calc ∑ i ∈ S, g i ≤ ∑ i ∈ S, h (φ i) := sum_le_sum hgh
    _ = ∑ k ∈ S.image φ, h k := (sum_image hφ).symm
    _ ≤ ∑ k ∈ T, h k := sum_le_sum_of_subset_of_nonneg
        (fun k hk => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hk; exact hST i hi)
        (fun k hk _ => h0 k hk)

namespace Chain

variable {D W : Type*} [Fintype D] [DecidableEq D] [DecidableEq W] (K : Chain D W)

lemma trace_append (p : W ⊕ D) (fs gs : List D) :
    K.trace p (fs ++ gs) = K.trace p fs ++ gs.map K.head := by
  simp [trace]

lemma vert_endPos_mem_trace (p : W ⊕ D) (fs : List D) : K.vert (endPos p fs) ∈ K.trace p fs := by
  rw [K.vert_endPos_eq_getLast]
  exact List.getLast_mem _

lemma vert_endPos_append_of_ne_nil (p : W ⊕ D) (fs : List D) {gs : List D} (hgs : gs ≠ []) :
    K.vert (endPos p (fs ++ gs)) = K.head (gs.getLast hgs) := by
  rw [endPos_eq_inr_getLast p (List.append_ne_nil_of_right_ne_nil fs hgs), vert_inr,
    List.getLast_append_of_ne_nil _ hgs]

lemma pathProb_singleton (p : W ⊕ D) (f : D) : K.pathProb p [f] = K.law p f := by
  simp [pathProb]

/-- **No shift.** If two splittings `fs ++ m = fs' ++ m'` of an alive word end their first parts at
the same vertex, they coincide. -/
lemma eq_of_append_eq_of_alive {p : W ⊕ D} {fs m fs' m' : List D} (heq : fs ++ m = fs' ++ m')
    (halive : (K.trace p (fs ++ m)).Nodup)
    (hv : K.vert (endPos p fs) = K.vert (endPos p fs')) : fs = fs' := by
  rcases List.append_eq_append_iff.mp heq with ⟨a', rfl, rfl⟩ | ⟨c', rfl, rfl⟩
  · rcases eq_or_ne a' [] with ha | ha
    · simp [ha]
    · exfalso
      rw [K.vert_endPos_append_of_ne_nil p fs ha] at hv
      rw [K.trace_append, List.nodup_append] at halive
      exact halive.2.2 _ (hv ▸ K.vert_endPos_mem_trace p fs) _
        (List.mem_map_of_mem (List.mem_append_left _ (List.getLast_mem ha))) rfl
  · rcases eq_or_ne c' [] with hc | hc
    · simp [hc]
    · exfalso
      rw [K.vert_endPos_append_of_ne_nil p fs' hc] at hv
      rw [List.append_assoc, K.trace_append, List.nodup_append] at halive
      exact halive.2.2 _ (hv.symm ▸ K.vert_endPos_mem_trace p fs') _
        (List.mem_map_of_mem (List.mem_append_left _ (List.getLast_mem hc))) rfl

/-- The repeat part of the end functional: the epoch ends by a step back into a visited vertex. -/
lemma sum_repeat_le_endW [Fintype W] (p : W ⊕ D) (G : List D → ℝ) (hG : ∀ fs, 0 ≤ G fs) (n : ℕ) :
    ∑ gs ∈ words D n, ∑ f, (if K.Alive ∅ p gs ∧ K.head f ∈ K.vis ∅ p gs then
        K.pathProb p gs * K.law (endPos p gs) f * G gs else 0) ≤
      K.endW n ∅ p (fun fs _ => G fs) := by
  rw [K.endW_eq_sum]
  refine sum_le_sum fun gs _ => ?_
  by_cases ha : K.Alive ∅ p gs
  · rw [if_pos ha, endTerm, mul_add, mul_sum]
    have h1 : 0 ≤ K.pathProb p gs * (K.kill (endPos p gs) * G gs) :=
      mul_nonneg (K.pathProb_nonneg _ _) (mul_nonneg (K.kill_nonneg _) (hG gs))
    refine le_add_of_nonneg_of_le h1 (sum_le_sum fun f _ => ?_)
    by_cases hf : K.head f ∈ K.vis ∅ p gs
    · rw [if_pos ⟨ha, hf⟩, if_pos hf]; ring_nf; exact le_rfl
    · rw [if_neg (fun h => hf h.2), if_neg hf, mul_zero]
  · rw [if_neg ha]
    exact (sum_eq_zero fun f _ => if_neg fun h => ha h.1).le

/-- **First-return charge.** Let every alive history `fs` carry a family `Γ fs` of nonempty words
that return to the current vertex and keep the extended history alive up to the return.  Then the
total probability of the extended histories, weighted by the exponential of the epoch's `R`-sum, is
at most the exponential moment of one epoch. -/
theorem firstReturn_le [Fintype W] (R : W → ℝ) (p : W ⊕ D) (Γ : List D → Finset (List D))
    (hΓ : ∀ fs, K.Alive ∅ p fs → ∀ c ∈ Γ fs, c ≠ [] ∧ K.Alive ∅ p (fs ++ c.dropLast) ∧
      ∀ l ∈ c.getLast?, K.head l = K.vert (endPos p fs)) :
    ∑ fs ∈ words D (Fintype.card W), (if K.Alive ∅ p fs then ∑ c ∈ Γ fs,
        K.pathProb p fs * K.pathProb (endPos p fs) c *
          Real.exp ((K.trace p (fs ++ c.dropLast)).map R).sum else 0) ≤
      K.expM R (Fintype.card W) ∅ p := by
  classical
  set N := Fintype.card W
  set G : List D → ℝ := fun gs => Real.exp ((K.trace p gs).map R).sum
  -- the left side as a sum over pairs
  set S := ((words D N).filter (K.Alive ∅ p)).sigma Γ
  have hL : (∑ fs ∈ words D N, (if K.Alive ∅ p fs then ∑ c ∈ Γ fs,
        K.pathProb p fs * K.pathProb (endPos p fs) c * G (fs ++ c.dropLast) else 0)) =
      ∑ x ∈ S, K.pathProb p x.1 * K.pathProb (endPos p x.1) x.2 * G (x.1 ++ x.2.dropLast) := by
    rw [sum_sigma, sum_filter]
  set T := (words D N) ×ˢ (univ : Finset (Option D))
  set h : List D × Option D → ℝ := fun y => match y.2 with
    | none => 0
    | some f => if K.Alive ∅ p y.1 ∧ K.head f ∈ K.vis ∅ p y.1 then
        K.pathProb p y.1 * K.law (endPos p y.1) f * G y.1 else 0
  have hR : ∑ y ∈ T, h y = ∑ gs ∈ words D N, ∑ f, (if K.Alive ∅ p gs ∧ K.head f ∈ K.vis ∅ p gs then
        K.pathProb p gs * K.law (endPos p gs) f * G gs else 0) := by
    rw [sum_product]
    refine sum_congr rfl fun gs _ => ?_
    rw [Fintype.sum_option]
    simp [h]
  have hmain : ∑ x ∈ S, K.pathProb p x.1 * K.pathProb (endPos p x.1) x.2 * G (x.1 ++ x.2.dropLast)
      ≤ ∑ y ∈ T, h y := by
    refine sum_le_sum_of_injOn' S T (fun x => (x.1 ++ x.2.dropLast, x.2.getLast?)) ?_ ?_ _ _ ?_ ?_
    · -- injectivity
      rintro ⟨fs, c⟩ hx ⟨fs', c'⟩ hx' hxx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hx1', hx2'⟩ := Finset.mem_sigma.mp hx'
      obtain ⟨hc0, hca, hcl⟩ := hΓ fs (Finset.mem_filter.mp hx1).2 c hx2
      obtain ⟨hc0', hca', hcl'⟩ := hΓ fs' (Finset.mem_filter.mp hx1').2 c' hx2'
      simp only [Prod.mk.injEq] at hxx
      obtain ⟨h1, h2⟩ := hxx
      have hl : c.getLast hc0 = c'.getLast hc0' := by
        have e1 := List.getLast?_eq_some_getLast hc0
        have e2 := List.getLast?_eq_some_getLast hc0'
        rw [h2, e2] at e1
        exact (Option.some.inj e1).symm
      have hv : K.vert (endPos p fs) = K.vert (endPos p fs') := by
        rw [← hcl _ (List.getLast?_eq_some_getLast hc0), ← hcl' _ (List.getLast?_eq_some_getLast hc0'),
          hl]
      have hfs := K.eq_of_append_eq_of_alive h1 hca.1 hv
      subst hfs
      have hm := List.append_cancel_left h1
      have hcc : c = c' := by
        rw [← List.dropLast_append_getLast hc0, ← List.dropLast_append_getLast hc0', hm, hl]
      subst hcc
      rfl
    · -- maps into the target
      rintro ⟨fs, c⟩ hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
      obtain ⟨-, hca, -⟩ := hΓ fs (Finset.mem_filter.mp hx1).2 c hx2
      simp only [T, mem_product, mem_univ, and_true, mem_words]
      have := K.length_lt_of_alive hca
      simp only [card_empty, Nat.sub_zero] at this
      omega
    · -- values
      rintro ⟨fs, c⟩ hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hc0, hca, hcl⟩ := hΓ fs (Finset.mem_filter.mp hx1).2 c hx2
      simp only [h, List.getLast?_eq_some_getLast hc0]
      have hmem : K.head (c.getLast hc0) ∈ K.vis ∅ p (fs ++ c.dropLast) := by
        rw [hcl _ (List.getLast?_eq_some_getLast hc0)]
        simp only [vis, empty_union, List.mem_toFinset, K.trace_append]
        exact List.mem_append_left _ (K.vert_endPos_mem_trace p fs)
      rw [if_pos ⟨hca, hmem⟩]
      have hsplit : K.pathProb (endPos p fs) c =
          K.pathProb (endPos p fs) c.dropLast * K.law (endPos p (fs ++ c.dropLast)) (c.getLast hc0) := by
        conv_lhs => rw [← List.dropLast_append_getLast hc0]
        rw [K.pathProb_append, K.pathProb_singleton, endPos_append]
      rw [hsplit, K.pathProb_append]
      ring_nf
      exact le_rfl
    · -- nonnegativity
      rintro ⟨gs, o⟩ -
      cases o with
      | none => exact le_rfl
      | some f =>
        simp only [h]
        split_ifs
        · exact mul_nonneg (mul_nonneg (K.pathProb_nonneg _ _) (K.law_nonneg _ _))
            (Real.exp_pos _).le
        · exact le_rfl
  rw [hL]
  calc _ ≤ ∑ y ∈ T, h y := hmain
    _ = _ := hR
    _ ≤ K.endW N ∅ p (fun fs _ => G fs) :=
        K.sum_repeat_le_endW p G (fun _ => (Real.exp_pos _).le) N
    _ = K.expM R N ∅ p := rfl

end Chain

end CriticalCounting.Ising.WalkNorm
