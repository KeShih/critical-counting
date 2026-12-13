import CriticalCounting.HardCore.Walk.Visits.Trial
import CriticalCounting.HardCore.Walk.Visits.Letters

/-!
# Restricted visits: the collision lower bound along a trace (Appendix C.1)

Paper, Appendix C.1:

> Fix a simple trace of length `k`, with vertex set `Γ`. Launch trials at each of the `d`
> nonincoming departure ports of its internal vertices. Stop at `Γ`, a repeat outside, or `l`
> steps. [...] Discard arrivals at trace endpoints and at each internal vertex's original
> incoming port (mass at most `2Δ + k − 1`). The remaining clean returns pair by reversal; at
> least half return to an earlier or equal anchor and so cause a collision. Outside repeats
> cause collisions as well. Averaging over the `d` slots and dropping the last `l` positions
> gives total raw collision probability, summed over the next-`l`-step windows of the displayed
> trace, at least `((d − 1)(k − 1) − 2Δ − Δm/l)/(2d) − l`.

## Setting

A trace is a chain of raw paths `c 0, c 1, …, c T` (head first) with `c (t + 1) ∈ Good G S 1 (c t)`:
`c (t + 1)` extends `c t` by one excursion ending at a new vertex of `S`. The trace vertex at
time `t` is `σ t = head (c t)`, its incoming neighbour is `inn t`, and `Γ` is the set of vertices
of `S` on `c T`. The raw collision probability of the window of `l` letters after time `t` is
`1 − gm G d S l (c t)` (`Visits/Letters.lean`, `cw_eq`).

## Main results

* `firstStop`: every surviving continuation of `c t` passes through a stopped trial path from
  `σ t` (a return to a future trace vertex, or a survivor at its `l`-th vertex of `S ∖ Γ`).
* `gm_le_Q`: hence `gm G d S l (c t) ≤ d⁻¹ Σ_p (future returns + survivors from σ t → p)`.
* `window_sum_ge`: **the collision lower bound**
  `Σ_{t < T + 1 − l} (1 − gm G d S l (c t)) ≥ ((d − 1)(T − 1) − (d + 1)(c₀ + 1) − (d + 1)m/l)/(2d) − (l − 1)`,
  `c₀` the number of vertices of `S` on `c 0`, `m = |S|`, for graphs of maximum degree `≤ d + 1`.

## Deviations

* `k − 1` letters of the paper correspond to `T` here, and the trace endpoints contribute
  `(d + 1)(c₀ + 1)` discarded ports (`c₀ = 1` when `c 0` reaches `S` for the first time at its
  head), so the constants differ slightly from the paper's display. Missing slots (degree
  `< d + 1`) are allowed: they count as collisions, exactly like repeats.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.HardCore.Walk.Visits

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

variable (G) in
/-- Returns to future vertices of `Γ` (not on the history `H`). -/
def Fut (S Γ : Finset V) (l : ℕ) (x p : V) (H : List V) : Finset (List V) :=
  (Ret G S Γ l x p).filter (HeadIn (Γ \ H.toFinset))

variable (G) in
/-- Returns to past vertices of `Γ` (on the history `H`). -/
def Past (S Γ : Finset V) (l : ℕ) (x p : V) (H : List V) : Finset (List V) :=
  (Ret G S Γ l x p).filter (fun π => ¬ HeadIn (Γ \ H.toFinset) π)

lemma take_two_eq {π : List V} {y u : V} (h : π.take 2 = [y, u]) : ∃ r, π = y :: u :: r := by
  match π, h with
  | a :: b :: r, h => simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at h;
                      exact ⟨r, by rw [h.1, h.2.1]⟩

lemma exists_take_two {π : List V} (h : 2 ≤ π.length) : ∃ y u r, π = y :: u :: r := by
  match π, h with
  | a :: b :: r, _ => exact ⟨a, b, r, rfl⟩

lemma two_le_of_mem_Tr {S Γ : Finset V} {l : ℕ} {x p : V} {π : List V}
    (h : π ∈ Tr G S Γ l x p) : 2 ≤ π.length :=
  (mem_Tr.1 h).1.1.length_le

lemma wt_dropLast_append (μ H : List V) (hμ : 2 ≤ μ.length) :
    wt d H (μ.dropLast ++ H) = (d : ℝ)⁻¹ * w2 d μ := by
  simp only [wt, w2, List.length_append, List.length_dropLast]
  rw [show μ.length - 1 + H.length - H.length = (μ.length - 2) + 1 by omega, pow_succ, mul_inv,
    mul_comm]

/-! ### First stops of surviving continuations -/

/-- **First stop.** Let `H = x :: H'` be the history (`x ∈ S`), and `f ++ p :: H` a simple
continuation. Either some initial piece `f₁ ++ [p]` of it (`f₁ <:+ f`) is a stopped trial from
`x → p` (a future return or a survivor), or the whole piece `f ++ [p]` is alive (misses `Γ` and
has fewer than `l` vertices of `S`). -/
lemma firstStop {S Γ : Finset V} {l : ℕ} (hl : 1 ≤ l) {x : V} (hxS : x ∈ S) (H' : List V)
    (p : V) : ∀ f : List V, (f ++ p :: x :: H').Nodup → (f ++ p :: x :: H').IsChain G.Adj →
      (∃ f₁, f₁ <:+ f ∧ (f₁ ++ [p, x] ∈ Fut G S Γ l x p (x :: H') ∨
          f₁ ++ [p, x] ∈ Aj G S Γ l l x p)) ∨
        ((∀ z ∈ f ++ [p], z ∉ Γ) ∧ (f ++ [p]).countP (· ∈ S) < l)
  | [], hnd, hch => by
    simp only [List.nil_append] at hnd hch
    have hpx : SExt G [p, x] [p, x] :=
      ⟨List.suffix_refl _, hnd.sublist (by simp), hch.take 2⟩
    have hTr : [p, x] ∈ Tr G S Γ l x p := by
      rw [mem_Tr]
      refine ⟨hpx, fun y hy _ => by simpa using hy, ?_⟩
      simp only [List.tail_cons, List.countP_singleton]
      split_ifs <;> omega
    have hpH : p ∉ x :: H' := (List.nodup_cons.1 hnd).1
    by_cases hpΓ : p ∈ Γ
    · refine Or.inl ⟨[], List.nil_suffix, Or.inl ?_⟩
      simp only [List.nil_append, Fut, Ret, mem_filter, headIn_cons, mem_sdiff,
        List.mem_toFinset]
      exact ⟨⟨hTr, hpΓ⟩, hpΓ, hpH⟩
    by_cases hpS : p ∈ S ∧ l = 1
    · refine Or.inl ⟨[], List.nil_suffix, Or.inr ?_⟩
      simp only [List.nil_append, Aj, mem_filter, headIn_cons, mem_sdiff]
      refine ⟨hTr, ⟨hpS.1, hpΓ⟩, ?_⟩
      simp [hpS.1, hxS, hpS.2]
    · refine Or.inr ⟨by simpa using hpΓ, ?_⟩
      simp only [List.nil_append, List.countP_singleton]
      split_ifs with h
      · have : l ≠ 1 := fun h' => hpS ⟨by simpa using h, h'⟩
        omega
      · omega
  | y :: f, hnd, hch => by
    have hnd' : (f ++ p :: x :: H').Nodup := (List.nodup_cons.1 hnd).2
    have hch' : (f ++ p :: x :: H').IsChain G.Adj := hch.tail
    rcases firstStop hl hxS H' p f hnd' hch' with ⟨f₁, hf₁, hmem⟩ | ⟨hav1, hav2⟩
    · exact Or.inl ⟨f₁, hf₁.trans (List.suffix_cons _ _), hmem⟩
    have hpre : y :: f ++ [p, x] <+: y :: f ++ p :: x :: H' := by
      refine ⟨H', ?_⟩; simp
    have hTr : y :: f ++ [p, x] ∈ Tr G S Γ l x p := by
      rw [mem_Tr]
      refine ⟨⟨List.suffix_append _ _, hnd.sublist hpre.sublist, hch.prefix hpre⟩, ?_, ?_⟩
      · intro z hz hzΓ
        simp only [List.cons_append, List.tail_cons] at hz
        rw [show f ++ [p, x] = (f ++ [p]) ++ [x] by simp, List.mem_append] at hz
        rcases hz with hz | hz
        · exact absurd hzΓ (hav1 z hz)
        · exact List.mem_singleton.1 hz
      · simp only [List.cons_append, List.tail_cons]
        rw [show f ++ [p, x] = (f ++ [p]) ++ [x] by simp, List.countP_append]
        simp only [List.countP_singleton, hxS, decide_true, if_true]
        omega
    have hyH : y ∉ x :: H' := by
      intro hy
      exact (List.nodup_cons.1 hnd).1 (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
    by_cases hyΓ : y ∈ Γ
    · refine Or.inl ⟨y :: f, List.suffix_refl _, Or.inl ?_⟩
      simp only [Fut, Ret, mem_filter, List.cons_append, headIn_cons, mem_sdiff,
        List.mem_toFinset]
      exact ⟨⟨by simpa using hTr, hyΓ⟩, hyΓ, hyH⟩
    by_cases hc : (y :: f ++ [p]).countP (· ∈ S) = l
    · have hyS : y ∈ S := by
        by_contra hyS
        rw [List.cons_append, List.countP_cons_of_neg (by simpa using hyS)] at hc
        omega
      refine Or.inl ⟨y :: f, List.suffix_refl _, Or.inr ?_⟩
      simp only [Aj, mem_filter]
      refine ⟨hTr, by simpa using ⟨hyS, hyΓ⟩, ?_⟩
      rw [show y :: f ++ [p, x] = (y :: f ++ [p]) ++ [x] by simp, List.countP_append, hc]
      simp [hxS]
    · refine Or.inr ⟨?_, ?_⟩
      · intro z hz
        simp only [List.cons_append, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hyΓ
        · exact hav1 z hz'
      · have : (y :: f ++ [p]).countP (· ∈ S) ≤ (f ++ [p]).countP (· ∈ S) + 1 := by
          rw [List.cons_append, List.countP_cons]; split_ifs <;> omega
        omega

/-- **Surviving continuations are covered by stopped trials.** With history `H = x :: H'`
(`Inv`: simple, `≥ 2` vertices, `x ∈ S`), the survival mass of `l` more vertices of `S` is at most
`d⁻¹ Σ_{p ≠ inn} (future returns + survivors of the trial from x → p)`. -/
theorem gm_le_Q (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {S Γ : Finset V} {l : ℕ}
    (hl : 1 ≤ l) {x u : V} {H'' : List V} (hH : Inv G S (x :: u :: H'')) :
    gm G d S l (x :: u :: H'') ≤ (d : ℝ)⁻¹ * ∑ p ∈ (G.neighborFinset x).erase u,
      (ms d (Fut G S Γ l x p (x :: u :: H'')) + ms d (Aj G S Γ l l x p)) := by
  set H := x :: u :: H'' with hHdef
  have hxS : x ∈ S := hH.2.2.2
  set C : Finset (Σ _ : V, List V) := ((G.neighborFinset x).erase u).sigma
    (fun p => Fut G S Γ l x p H ∪ Aj G S Γ l l x p) with hC
  have key := kraft_cover_idx (d := d) hd hdeg (q := H) hH.2.2.1 (Good G S l H) C
    (fun k => k.2.dropLast ++ H) (fun γ hγ => (mem_Good.1 hγ).1) (Good_anti S l H)
    (fun k _ => List.suffix_append _ _) ?_
  · refine (key.trans (le_of_eq ?_))
    rw [hC, sum_sigma, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have hdisj : Disjoint (Fut G S Γ l x p H) (Aj G S Γ l l x p) := by
      rw [disjoint_left]
      intro π h1 h2
      simp only [Fut, Ret, Aj, mem_filter] at h1 h2
      obtain ⟨y, m, rfl⟩ := shape (mem_Tr.1 h1.1.1).1.1
      simp only [headIn_cons, mem_sdiff] at h1 h2
      exact h2.2.1.2 h1.1.2
    rw [sum_union hdisj, ms, ms, mul_add, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun μ hμ => wt_dropLast_append μ H ?_
      exact two_le_of_mem_Tr (mem_filter.1 (mem_filter.1 hμ).1).1
    · refine sum_congr rfl fun μ hμ => wt_dropLast_append μ H ?_
      exact two_le_of_mem_Tr (mem_filter.1 hμ).1
  · intro γ hγ
    rw [mem_Good] at hγ
    obtain ⟨⟨⟨e, rfl⟩, hnd, hch⟩, _, hcnt⟩ := hγ
    rcases List.eq_nil_or_concat e with rfl | ⟨f, p, rfl⟩
    · simp at hcnt; omega
    rw [List.concat_eq_append] at hnd hch hcnt ⊢
    have hnd' : (f ++ p :: x :: u :: H'').Nodup := by
      rw [List.append_assoc, List.singleton_append] at hnd; exact hnd
    have hch' : (f ++ p :: x :: u :: H'').IsChain G.Adj := by
      rw [List.append_assoc, List.singleton_append] at hch; exact hch
    rcases firstStop hl hxS (u :: H'') p f hnd' hch' with ⟨f₁, hf₁, hmem⟩ | ⟨_, hav⟩
    · have hpH : p ∉ x :: u :: H'' := (List.nodup_cons.1 (List.nodup_append.1 hnd').2.1).1
      have hpu : p ≠ u := fun h => hpH (by rw [h]; simp)
      have hadj : G.Adj x p := by
        have := hch'.suffix (List.suffix_append f (p :: x :: u :: H''))
        exact (List.isChain_cons_cons.1 this).1.symm
      refine ⟨⟨p, f₁ ++ [p, x]⟩, ?_, ?_⟩
      · rw [hC, mem_sigma]
        exact ⟨mem_erase.2 ⟨hpu, (G.mem_neighborFinset x p).2 hadj⟩, mem_union.2 hmem⟩
      · show (f₁ ++ [p, x]).dropLast ++ H <:+ f ++ [p] ++ H
        rw [show f₁ ++ [p, x] = (f₁ ++ [p]) ++ [x] by simp, List.dropLast_concat]
        obtain ⟨g, rfl⟩ := hf₁
        exact ⟨g, by simp⟩
    · exfalso
      rw [List.countP_append] at hcnt
      omega

/-! ### Dart counting -/

variable (G) in
/-- Darts `(y, u)` into a vertex set `A` (`u` a neighbour of `y`). -/
def dartsInto (A : Finset V) : Finset (V × V) :=
  A.biUnion (fun y => (G.neighborFinset y).image (fun u => (y, u)))

lemma mem_dartsInto {A : Finset V} {y u : V} : (y, u) ∈ dartsInto G A ↔ y ∈ A ∧ G.Adj y u := by
  simp [dartsInto]

lemma card_dartsInto_le (hdeg : ∀ v, G.degree v ≤ d + 1) (A : Finset V) :
    (dartsInto G A).card ≤ (d + 1) * A.card := by
  calc (dartsInto G A).card ≤ ∑ y ∈ A, ((G.neighborFinset y).image (fun u => (y, u))).card :=
        card_biUnion_le
    _ ≤ ∑ _y ∈ A, (d + 1) := by
        refine sum_le_sum fun y _ => card_image_le.trans ?_
        rw [G.card_neighborFinset_eq_degree]; exact hdeg y
    _ = (d + 1) * A.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Dart cover.** If the trial paths `Q a` of a family of launches from `Γ` all arrive through
darts of `D`, their total mass is at most `|D|` (each port gets mass at most one). -/
theorem sum_ms_le_card (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {S Γ : Finset V} {l : ℕ}
    {κ : Type*} (J : Finset κ) (X P : κ → V) (hX : ∀ a ∈ J, X a ∈ Γ)
    (hinj : ∀ a ∈ J, ∀ b ∈ J, X a = X b → P a = P b → a = b) (Q : κ → Finset (List V))
    (hQ : ∀ a ∈ J, Q a ⊆ Tr G S Γ l (X a) (P a)) (D : Finset (V × V))
    (hD : ∀ a ∈ J, ∀ π ∈ Q a, ∃ b ∈ D, π.take 2 = [b.1, b.2]) :
    ∑ a ∈ J, ms d (Q a) ≤ D.card := by
  calc ∑ a ∈ J, ms d (Q a)
      ≤ ∑ a ∈ J, ∑ b ∈ D, ms d ((Q a).filter (fun π => π.take 2 = [b.1, b.2])) :=
        sum_le_sum fun a ha => sum_le_sum_cover (Q a) D (fun b π => π.take 2 = [b.1, b.2])
          (w2 d) (fun _ _ => w2_nonneg _) (hD a ha)
    _ = ∑ b ∈ D, ∑ a ∈ J, ms d ((Q a).filter (fun π => π.take 2 = [b.1, b.2])) := sum_comm
    _ ≤ ∑ b ∈ D, ∑ a ∈ J,
          ms d ((Tr G S Γ l (X a) (P a)).filter (fun π => π.take 2 = [b.1, b.2])) :=
        sum_le_sum fun b _ => sum_le_sum fun a ha => ms_mono (filter_subset_filter _ (hQ a ha))
    _ ≤ ∑ _b ∈ D, (1 : ℝ) :=
        sum_le_sum fun b _ => port_le_one hd hdeg J X P hX hinj b.1 b.2
    _ = D.card := by simp

/-! ### Pairing -/

/-- **At least half of a symmetric nonnegative mass goes to an earlier or equal anchor.** -/
lemma pairing {ι : Type*} (J : Finset ι) (pos : ι → ℕ) (Tm : ι → ι → ℝ)
    (hnn : ∀ a ∈ J, ∀ b ∈ J, 0 ≤ Tm a b) (hsym : ∀ a ∈ J, ∀ b ∈ J, Tm a b = Tm b a) :
    ∑ a ∈ J, ∑ b ∈ J, Tm a b ≤ 2 * ∑ a ∈ J, ∑ b ∈ J.filter (fun b => pos b ≤ pos a), Tm a b := by
  have hsplit : ∀ a ∈ J, ∑ b ∈ J, Tm a b = ∑ b ∈ J.filter (fun b => pos b ≤ pos a), Tm a b +
      ∑ b ∈ J, (if pos a < pos b then Tm a b else 0) := by
    intro a _
    rw [← sum_filter_add_sum_filter_not J (fun b => pos b ≤ pos a), sum_filter]
    congr 1
    rw [sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : pos a < pos b
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  have hswap : ∑ a ∈ J, ∑ b ∈ J, (if pos a < pos b then Tm a b else 0) ≤
      ∑ a ∈ J, ∑ b ∈ J.filter (fun b => pos b ≤ pos a), Tm a b := by
    rw [sum_comm]
    refine sum_le_sum fun b hb => ?_
    rw [sum_filter]
    refine sum_le_sum fun a ha => ?_
    by_cases h : pos a < pos b
    · rw [if_pos h, if_pos h.le, hsym a ha b hb]
    · rw [if_neg h]
      split_ifs
      · exact hnn b hb a ha
      · exact le_refl 0
  rw [sum_congr rfl hsplit, sum_add_distrib]
  linarith

end CriticalCounting.HardCore.Walk.Visits
