import CriticalCounting.Ising.WalkNorm.Main
import CriticalCounting.Ising.WalkNorm.Coupling
import CriticalCounting.Ising.WalkNorm.Raw

/-!
# Case (c): cycles avoiding the incoming edge and meeting the older prefix

The last part of step (iv) of the proof of the walk-norm estimate (3) (Section 1.3 of *Critical
Ising and Hard-Core Counting: compact self-contained proof*):

> Otherwise, number the positions in the raw walk and write `J(i)` for the final index of the
> longest simple word starting at `i`. [...] After following the cycle, couple the two opposite
> orientations by forcing the reverse of the old incoming dart `a`, then use the same
> continuation. Both whole events have exactly the same probability `w(C) w(a) h(ā)/h(a)`, within
> fixed factors of `w(C)`; the cycle avoids `a`, so that reverse departure is legal. [...] In at
> least one orientation the jump interval therefore contains the actual first global repeat index
> minus one. A realized walk has at most one such interval. The weighted witnessing cycle lies
> within the first and next fresh simple epochs; their exponential moment pays its exponential
> factor. This proves a constant charge for the avoid-incoming cycles.

## Proof outline (as formalized)

For an alive history `fs` with incoming dart `a` and an oriented cycle `c` of class C:

1. `pathProb (inr a) (c ++ [rev a]) = w(c) · w(a) h(rev a)/h(a) ≥ w(c)/d²`, the same for the
   reversed cycle (`pathProb_cyc_back`).
2. Inserting the total mass `1` of the raw continuation `z` from `rev a` and the coupling
   `1 ≤ [Good c z] + [Good (rev c) z]` (`coupling`), then exchanging `c ↔ rev c`, gives
   `prob(fs) wexp(c)`-sums `≤ 2 d² ∑ prob(fs ++ c ++ [rev a] ++ z) ω [Good] e^{R(C)}`.
3. `(fs, c, z) ↦ fs ++ c ++ [rev a] ++ z` is injective on the `Good` triples (`good_unique` and
   the simplicity of the loop), and `e^{R(C)}` is at most the exponential of the first and the
   next fresh epoch of that raw word (`exp_sum_heads_le_twoF`).
4. The two-epoch exponential moment is at most `(1 − M(R))^{−2}` (`rawE_twoF_le_sq`).

## Main results

* `caseCBound`: the statement `CaseCBound` of `Main` holds.
* `walkNorm`: **the walk-norm estimate (3)**, `M(r_R) ≤ C_Δ (1 − M(R))^{−2}` with
  `C_Δ = 3d (1 + K_B) + 2d² (1/2 + K_B)`, `K_B = d (d + (d+1)/(d−1))` (`= 150` for `Δ = 3`);
  `portExpansion_walkNorm` is the case of the port expansion `G̃` of a simple graph.
* `rR_le`: "in particular `M` also bounds the supremum norm": `r_R(x) ≤ C_Δ (1 − M(R))^{−2}`.

## Deviations

* The raw walk is run to a finite horizon `2|Ũ| + 1` (it is killed or stopped there); the
  continuation `z` only needs to be finite for the coupling.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Ising.WalkNorm

open CriticalCounting.Ising.Proposal WeightedMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ) (hΔ : 2 ≤ Δ)
  (hinj : Function.Injective (H.endPort pf ps)) (U : Finset (V × Fin Δ))

local notation "K" => propChain H pf ps hΔ hinj U
local notation "N" => Fintype.card (V × Fin Δ)
local notation "X" => H.expand Δ pf ps

/-! ### Reversed cycles -/

/-- The reversal of a word of darts. -/
abbrev revW (c : List (XDart V E Δ)) : List (XDart V E Δ) := (c.map rev).reverse

lemma revW_revW (c : List (XDart V E Δ)) : revW (revW c) = c := by
  simp [revW, List.map_reverse, List.map_map, Function.comp_def]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma length_revW (c : List (XDart V E Δ)) : (revW c).length = c.length := by simp [revW]

lemma wordWeight_revW (c : List (XDart V E Δ)) : wordWeight (revW c) = wordWeight c := by
  unfold wordWeight revW
  rw [List.map_reverse, List.prod_reverse, List.map_map]
  congr 2
  funext f; simp

/-- The tails of a cycle: the root, then the heads of all but the last dart. -/
lemma IsOCyc.map_tail {x : V × Fin Δ} {c : List (XDart V E Δ)} (hc : IsOCyc H pf ps U x c) :
    c.map (dartTail X) = x :: c.dropLast.map (dartHead X) := by
  have key : ∀ (g : XDart V E Δ) (m : List (XDart V E Δ)), (g :: m).IsChain (Link H pf ps) →
      m.map (dartTail X) = (g :: m).dropLast.map (dartHead X) := by
    intro g m
    induction m generalizing g with
    | nil => intro; simp
    | cons g' m ih =>
      intro hch
      rw [List.isChain_cons_cons] at hch
      rw [List.map_cons, ih g' hch.2, hch.1.1]
      simp
  rw [key _ _ hc.chain_getLast, List.dropLast_cons_of_ne_nil hc.ne_nil, List.map_cons,
    hc.head_getLast]

lemma IsOCyc.heads_revW {x : V × Fin Δ} {c : List (XDart V E Δ)} (hc : IsOCyc H pf ps U x c) :
    (revW c).map (dartHead X) = (c.dropLast.map (dartHead X)).reverse ++ [x] := by
  rw [revW, List.map_reverse, List.map_map]
  have : (dartHead X ∘ rev : XDart V E Δ → V × Fin Δ) = dartTail X := by
    funext f; simp
  rw [this, hc.map_tail]
  simp

lemma IsOCyc.heads_eq {x : V × Fin Δ} {c : List (XDart V E Δ)} (hc : IsOCyc H pf ps U x c) :
    c.map (dartHead X) = c.dropLast.map (dartHead X) ++ [x] := by
  conv_lhs => rw [← List.dropLast_append_getLast hc.ne_nil]
  rw [List.map_append, List.map_singleton, hc.head_getLast]

lemma IsOCyc.sumR_revW {x : V × Fin Δ} {c : List (XDart V E Δ)} (hc : IsOCyc H pf ps U x c)
    (R : V × Fin Δ → ℝ) :
    ((revW c).map fun f => R (dartHead X f)).sum = (c.map fun f => R (dartHead X f)).sum := by
  have h1 : ((revW c).map fun f => R (dartHead X f)) = ((revW c).map (dartHead X)).map R := by
    rw [List.map_map]; rfl
  have h2 : (c.map fun f => R (dartHead X f)) = (c.map (dartHead X)).map R := by
    rw [List.map_map]; rfl
  rw [h1, h2, hc.heads_revW, hc.heads_eq, List.map_append, List.map_append, List.sum_append,
    List.sum_append, List.map_reverse, List.sum_reverse]

/-- Class C is preserved by reversal. -/
lemma classC_revW {p₀ : (V × Fin Δ) ⊕ XDart V E Δ} {fs c : List (XDart V E Δ)}
    {x : V × Fin Δ} (hc : IsOCyc H pf ps U x c) (hC : ClassC H pf ps hΔ hinj U p₀ fs c) :
    ClassC H pf ps hΔ hinj U p₀ fs (revW c) := by
  obtain ⟨⟨a, hq, h1, h2⟩, hfr⟩ := hC
  refine ⟨⟨a, hq, ?_, ?_⟩, ?_⟩
  · intro f hf
    rw [revW, List.head?_reverse, List.getLast?_map] at hf
    obtain ⟨l, hl, rfl⟩ := Option.mem_map.mp hf
    exact fun h => h2 l hl (rev_injective h)
  · intro l hl
    rw [revW, List.getLast?_reverse, List.head?_map] at hl
    obtain ⟨f, hf, rfl⟩ := Option.mem_map.mp hl
    intro h
    exact h1 f hf (by rw [← h, rev_rev])
  · intro hF
    apply hfr
    intro v hv hvt
    have hrc := hc.reverse
    apply hF v _ hvt
    -- the inner vertices of the reversed cycle are those of `c`, reversed
    have e := hrc.heads_eq
    rw [hc.heads_revW] at e
    have : (revW c).dropLast.map (dartHead X) = (c.dropLast.map (dartHead X)).reverse := by
      have := congrArg List.dropLast e
      simpa using this.symm
    rw [this, List.mem_reverse]
    exact hv

/-! ### Following the cycle and then the reverse of the incoming dart -/

/-- After a history of positive probability, the position is valid. -/
lemma valid_endPos {p₀ : (V × Fin Δ) ⊕ XDart V E Δ} {fs : List (XDart V E Δ)}
    (hp : (K).pathProb p₀ fs ≠ 0) (hfs : fs ≠ []) : (K).valid (endPos p₀ fs) := by
  rw [endPos_eq_inr_getLast p₀ hfs]
  have e := List.dropLast_append_getLast hfs
  rw [← e, (K).pathProb_append, (K).pathProb_singleton] at hp
  exact (K).valid_step _ _ (right_ne_zero_of_mul hp)

/-- Following a class-C cycle and then the reverse of the incoming dart: the probability is
`w(c) · (w(a) h(rev a)/h(a))`. -/
lemma pathProb_cyc_back {a : XDart V E Δ} (ha : Present H pf ps U a) {c : List (XDart V E Δ)}
    (hc : IsOCyc H pf ps U (dartHead X a) c) (h1 : ∀ f ∈ c.head?, f ≠ rev a)
    (h2 : ∀ l ∈ c.getLast?, l ≠ a) :
    (K).pathProb (Sum.inr a) (c ++ [rev a]) = wordWeight c * (w a * h (rev a) / h a) := by
  rw [pathProb_inr]
  obtain ⟨g, l, rfl⟩ := List.exists_cons_of_ne_nil hc.ne_nil
  have hlink1 : Link H pf ps a g := ⟨hc.tail_head, h1 g rfl⟩
  have hlast := hc.head_getLast
  have hlink2 : Link H pf ps ((g :: l).getLast hc.ne_nil) (rev a) :=
    ⟨by rw [dartTail_rev, hlast],
      fun h => h2 _ (List.getLast?_eq_some_getLast hc.ne_nil) (rev_injective h).symm⟩
  have hchain : (a :: ((g :: l) ++ [rev a])).IsChain (Link H pf ps) := by
    rw [← List.cons_append]
    refine List.IsChain.append (List.isChain_cons_cons.mpr ⟨hlink1, hc.chain'⟩)
      (List.isChain_singleton _) ?_
    intro x hx y hy
    rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hc.ne_nil] at hx
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx; subst hy
    exact hlink2
  have hw : IsWord H pf ps U a ((g :: l) ++ [rev a]) :=
    isWord_of_chain H pf ps a _ hchain (fun f hf => by
      rcases List.mem_append.mp hf with hf | hf
      · exact hc.present f hf
      · rw [List.mem_singleton.mp hf]; exact (present_rev H pf ps).mpr ha)
  rw [wordProb_eq H pf ps hΔ U a _ hw]
  simp only [wordWeight, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, w_rev]
  rw [show (a :: ((g :: l) ++ [rev a])).getLast (List.cons_ne_nil _ _) = rev a by simp]
  ring

include hΔ in
lemma inv_d_sq_le (a : XDart V E Δ) : 1 / dR Δ ^ 2 ≤ w a * h (rev a) / h a := by
  have hd := dR_pos hΔ
  have hw := w_pos hΔ a
  have hwa : 1 / dR Δ ≤ w a := by
    obtain ⟨_ | _, b⟩ := a
    · simp only [w]; exact (div_le_one hd).mpr (one_le_dR hΔ)
    · simp [w]
  have hh1 := inv_le_h hΔ (rev a)
  have hha := h_pos hΔ a
  have hha1 := h_le_one hΔ a
  rw [le_div_iff₀ hha]
  calc 1 / dR Δ ^ 2 * h a ≤ 1 / dR Δ ^ 2 * 1 := by gcongr
    _ = 1 / dR Δ * (1 / dR Δ) := by ring
    _ ≤ w a * h (rev a) := by
        gcongr

/-! ### The exponential factor of the cycle is paid by two epochs -/

lemma alive_append_singleton {A : Finset (V × Fin Δ)} {p : (V × Fin Δ) ⊕ XDart V E Δ}
    {fs : List (XDart V E Δ)} {g : XDart V E Δ} (ha : (K).Alive A p fs)
    (hg : (K).head g ∉ (K).vis A p fs) : (K).Alive A p (fs ++ [g]) := by
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Chain.trace_append, List.map_singleton, List.nodup_append]
    refine ⟨ha.1, List.nodup_singleton _, fun u hu v hv huv => ?_⟩
    rw [List.mem_singleton.mp hv] at huv
    exact hg (Finset.mem_union_right _ (List.mem_toFinset.mpr (huv ▸ hu)))
  · rw [List.map_append, List.map_singleton] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ha.2 v hv
    · rw [List.mem_singleton.mp hv]
      exact fun h => hg (Finset.mem_union_left _ h)

/-- The first step leaving the alive region. -/
lemma first_exit {A : Finset (V × Fin Δ)} {p : (V × Fin Δ) ⊕ XDart V E Δ} :
    ∀ (w fs : List (XDart V E Δ)), (K).Alive A p fs → ¬ (K).Alive A p (fs ++ w) →
      ∃ w' g w'', w = w' ++ g :: w'' ∧ (K).Alive A p (fs ++ w') ∧
        (K).head g ∈ (K).vis A p (fs ++ w')
  | [], fs, ha, hn => absurd (by simpa using ha) hn
  | g :: w, fs, ha, hn => by
    by_cases hg : (K).head g ∈ (K).vis A p fs
    · exact ⟨[], g, w, rfl, by simpa using ha, by simpa using hg⟩
    · have ha' := alive_append_singleton H pf ps hΔ hinj U ha hg
      obtain ⟨w', g', w'', rfl, h1, h2⟩ := first_exit w (fs ++ [g]) ha' (by simpa using hn)
      exact ⟨g :: w', g', w'', rfl, by simpa using h1, by simpa using h2⟩

/-- **The weighted witnessing cycle lies within the first and the next fresh epoch.** -/
theorem exp_sum_heads_le_twoF {R : V × Fin Δ → ℝ} (hR : ∀ v, 0 ≤ R v)
    {p₀ : (V × Fin Δ) ⊕ XDart V E Δ} {fs c : List (XDart V E Δ)} (ha : (K).Alive ∅ p₀ fs)
    (hc : IsOCyc H pf ps U ((K).vert (endPos p₀ fs)) c)
    (hnf : ¬ Fresh H pf ps hΔ hinj U p₀ fs c) (rest : List (XDart V E Δ)) :
    Real.exp ((c.map fun f => R (dartHead X f)).sum) ≤ (K).twoF R ∅ p₀ (fs ++ c ++ rest) := by
  set x := (K).vert (endPos p₀ fs)
  have hnot : ¬ (K).Alive ∅ p₀ (fs ++ c.dropLast) := by
    intro h
    apply hnf
    intro v hv hvt
    have := h.1
    rw [Chain.trace_append, List.nodup_append] at this
    exact this.2.2 v hvt v hv rfl
  obtain ⟨w', g, w'', hsplit, ha', hg⟩ := first_exit H pf ps hΔ hinj U _ fs ha hnot
  obtain ⟨l, hl⟩ : ∃ l, c.getLast hc.ne_nil = l := ⟨_, rfl⟩
  have hcdec : c = w' ++ g :: (w'' ++ [l]) := by
    conv_lhs => rw [← List.dropLast_append_getLast hc.ne_nil, hsplit]
    simp [hl]
  have hu : fs ++ c ++ rest = (fs ++ w') ++ g :: (w'' ++ [l] ++ rest) := by
    conv_lhs => rw [hcdec]
    simp
  rw [hu, (K).twoF_append R ∅ p₀ (fs ++ w') g _ ha' hg]
  -- the second epoch: `g, w'', last` is alive from scratch
  have hheads := hc.heads_eq
  have hnd := hc.nodup
  rw [hcdec] at hnd
  have ha2 : (K).Alive ∅ (Sum.inr g) (w'' ++ [l]) := by
    refine ⟨?_, fun v _ => Finset.notMem_empty v⟩
    have : (K).trace (Sum.inr g) (w'' ++ [l]) =
        (g :: (w'' ++ [l])).map (dartHead X) := by
      simp [Chain.trace]
    rw [this]
    rw [List.map_append] at hnd
    exact (List.nodup_append.mp hnd).2.1
  have h2 := (K).psiF_append_ge hR ∅ (Sum.inr g) _ rest ha2
  have he1 := Real.exp_pos (((K).trace p₀ (fs ++ w')).map R).sum
  calc Real.exp ((c.map fun f => R (dartHead X f)).sum)
      ≤ Real.exp (((K).trace p₀ (fs ++ w')).map R).sum *
          Real.exp (((K).trace (Sum.inr g) (w'' ++ [l])).map R).sum := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [hcdec]
        simp only [Chain.trace, List.map_append, List.map_cons,
          List.sum_append, List.sum_cons, List.map_map, Function.comp_def, Chain.vert_inr,
          propChain_head, List.map_nil, List.sum_nil]
        have h0 : 0 ≤ R ((K).vert p₀) + ((fs.map fun f => R (dartHead X f))).sum := by
          refine add_nonneg (hR _) (List.sum_nonneg ?_)
          intro y hy
          obtain ⟨f, -, rfl⟩ := List.mem_map.mp hy
          exact hR _
        linarith
    _ ≤ _ := by gcongr

/-! ### The charge of class C -/

/-- The forced backward step after the cycle: the reverse of the incoming dart (none at a loose
start). -/
def backD : (V × Fin Δ) ⊕ XDart V E Δ → List (XDart V E Δ)
  | Sum.inl _ => []
  | Sum.inr a => [rev a]

/-- The raw word: history, cycle, reverse of the incoming dart, continuation. -/
def uWord (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (fs c z : List (XDart V E Δ)) : List (XDart V E Δ) :=
  fs ++ c ++ backD (endPos p₀ fs) ++ z

/-- The horizon left for the continuation. -/
def mlen (fs c : List (XDart V E Δ)) : ℕ := (2 * N + 1) - fs.length - c.length - 1

open Classical in
/-- The indicator that the jump interval at the cycle's root contains the first repeat minus one
(`Good`), for the raw word `uWord p₀ fs c z`. -/
def goodInd (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (fs c z : List (XDart V E Δ)) : ℝ :=
  if Good ((K).trace p₀ (uWord p₀ fs c z)) fs.length then 1 else 0

/-- The charged weight of `(fs, c, z)`. -/
def Qv (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (R : V × Fin Δ → ℝ) (fs c z : List (XDart V E Δ)) : ℝ :=
  (K).pathProb p₀ (uWord p₀ fs c z) *
    (K).omega (mlen fs c) (endPos p₀ (fs ++ c ++ backD (endPos p₀ fs))) z *
      goodInd H pf ps hΔ hinj U p₀ fs c z *
        Real.exp ((c.map fun f => R (dartHead X f)).sum)

lemma goodInd_nonneg (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (fs c z : List (XDart V E Δ)) :
    0 ≤ goodInd H pf ps hΔ hinj U p₀ fs c z := by
  unfold goodInd; split_ifs <;> norm_num

lemma Qv_nonneg (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (R : V × Fin Δ → ℝ)
    (fs c z : List (XDart V E Δ)) : 0 ≤ Qv H pf ps hΔ hinj U p₀ R fs c z := by
  unfold Qv
  have := goodInd_nonneg H pf ps hΔ hinj U p₀ fs c z
  have := (K).omega_nonneg (mlen fs c) (endPos p₀ (fs ++ c ++ backD (endPos p₀ fs))) z
  have := (K).pathProb_nonneg p₀ (uWord p₀ fs c z)
  positivity

/-- Two oriented cycles rooted at the same vertex, one a prefix of a word starting with the
other, coincide. -/
lemma eq_of_append_eq_cyc {x : V × Fin Δ} {c c' r r' : List (XDart V E Δ)}
    (hc : IsOCyc H pf ps U x c) (hc' : IsOCyc H pf ps U x c') (h : c ++ r = c' ++ r') : c = c' := by
  have key : ∀ {c c' : List (XDart V E Δ)} {k : List (XDart V E Δ)}, IsOCyc H pf ps U x c →
      IsOCyc H pf ps U x c' → c' = c ++ k → k = [] := by
    intro c c' k hc hc' he
    by_contra hk
    have hnd := hc'.nodup
    rw [he, List.map_append, List.nodup_append] at hnd
    have h1 : x ∈ c.map (dartHead X) := by
      rw [hc.heads_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
    have h2 : x ∈ k.map (dartHead X) := by
      have := hc'.head_getLast
      have e : c'.getLast hc'.ne_nil = k.getLast hk := by
        simp only [he]; rw [List.getLast_append_of_ne_nil _ hk]
      rw [e] at this
      rw [← this]
      exact List.mem_map_of_mem (List.getLast_mem hk)
    exact hnd.2.2 x h1 x h2 rfl
  rcases List.append_eq_append_iff.mp h with ⟨k, rfl, -⟩ | ⟨k, rfl, -⟩
  · rw [key hc hc' rfl, List.append_nil]
  · rw [key hc' hc rfl, List.append_nil]

open Classical in
/-- **Claim per cycle**: coupling the two orientations. -/
lemma wexp_le_sum_Qv (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (R : V × Fin Δ → ℝ)
    {fs : List (XDart V E Δ)} (ha : (K).Alive ∅ p₀ fs) (hp : (K).pathProb p₀ fs ≠ 0)
    {c : List (XDart V E Δ)} (hcS : c ∈ (OCyc H pf ps U ((K).vert (endPos p₀ fs))).filter
      (ClassC H pf ps hΔ hinj U p₀ fs)) :
    (K).pathProb p₀ fs * wexp H pf ps R c ≤ dR Δ ^ 2 *
      ∑ z ∈ words (XDart V E Δ) (mlen fs c),
        (Qv H pf ps hΔ hinj U p₀ R fs c z + Qv H pf ps hΔ hinj U p₀ R fs (revW c) z) := by
  obtain ⟨hcO, hC⟩ := mem_filter.mp hcS
  have hc := (mem_OCyc H pf ps).mp hcO
  have hfs : fs ≠ [] := by
    rintro rfl; exact hC.2 (fresh_nil H pf ps hΔ hinj U p₀ hc)
  set a := fs.getLast hfs
  have hq : endPos p₀ fs = Sum.inr a := endPos_eq_inr_getLast p₀ hfs
  have hpa : Present H pf ps U a := by
    have := valid_endPos H pf ps hΔ hinj U hp hfs; rwa [hq] at this
  obtain ⟨⟨a', hq', h1, h2⟩, hnf⟩ := hC
  rw [hq] at hq'; cases hq'
  have hx : (K).vert (endPos p₀ fs) = dartHead X a := by rw [hq]; rfl
  rw [hx] at hc
  have hrc := hc.reverse
  have hCr := classC_revW H pf ps hΔ hinj U hc ⟨⟨a, hq, h1, h2⟩, hnf⟩
  obtain ⟨⟨a'', hq'', h1r, h2r⟩, hnfr⟩ := hCr
  rw [hq] at hq''; cases hq''
  -- the probabilities of the two orientations
  set κ := w a * h (rev a) / h a
  have hP := pathProb_cyc_back H pf ps hΔ hinj U hpa hc h1 h2
  have hPr := pathProb_cyc_back H pf ps hΔ hinj U hpa hrc h1r h2r
  rw [wordWeight_revW] at hPr
  have hκ := inv_d_sq_le hΔ a
  have hd := dR_pos hΔ
  have hd2 : 0 < dR Δ ^ 2 := by positivity
  -- the exponential weights agree
  set Ee := Real.exp ((c.map fun f => R (dartHead X f)).sum)
  have hEr : Real.exp (((revW c).map fun f => R (dartHead X f)).sum) = Ee := by
    rw [hc.sumR_revW]
  -- the continuation mass
  set q := Sum.inr (rev a) with hqdef
  have hend : ∀ c' : List (XDart V E Δ), c' ≠ [] →
      endPos p₀ (fs ++ c' ++ backD (endPos p₀ fs)) = q := by
    intro c' _
    rw [hq, backD, endPos_eq_inr_getLast p₀ (by simp)]
    simp [hqdef]
  have hmass : ∑ z ∈ words (XDart V E Δ) (mlen fs c),
      (K).pathProb q z * (K).omega (mlen fs c) q z = 1 := by
    have := (K).rawE_eq_sum (mlen fs c) q (fun _ => 1)
    rw [(K).rawE_const] at this
    simpa using this.symm
  have hlen : mlen fs (revW c) = mlen fs c := by simp [mlen]
  -- the probability of the raw words
  have hprob : ∀ (c' : List (XDart V E Δ)) (z : List (XDart V E Δ)), c' ≠ [] →
      (K).pathProb p₀ (uWord p₀ fs c' z) =
        (K).pathProb p₀ fs * (K).pathProb (Sum.inr a) (c' ++ [rev a]) * (K).pathProb q z := by
    intro c' z hc'
    rw [uWord, (K).pathProb_append, hend c' hc', List.append_assoc, (K).pathProb_append, hq,
      backD]
  -- the coupling
  have hcoup : ∀ z, 1 ≤ goodInd H pf ps hΔ hinj U p₀ fs c z +
      goodInd H pf ps hΔ hinj U p₀ fs (revW c) z := by
    intro z
    -- the traces of the two raw words
    set P₀ := ((K).trace p₀ fs).dropLast
    set D := c.dropLast.map (dartHead X)
    set ζ := dartTail X a :: z.map (dartHead X)
    have htr : (K).trace p₀ fs = P₀ ++ [dartHead X a] := by
      rw [← hx, (K).vert_endPos_eq_getLast]
      exact (List.dropLast_append_getLast _).symm
    have hP₀len : P₀.length = fs.length := by
      simp [P₀, Chain.trace]
    have hu1 : (K).trace p₀ (uWord p₀ fs c z) = P₀ ++ dartHead X a :: (D ++ dartHead X a :: ζ) := by
      rw [uWord, hq, backD, Chain.trace_append, Chain.trace_append, Chain.trace_append, htr]
      rw [show c.map (K).head = D ++ [dartHead X a] from hc.heads_eq]
      simp [ζ]
    have hu2 : (K).trace p₀ (uWord p₀ fs (revW c) z) =
        P₀ ++ dartHead X a :: (D.reverse ++ dartHead X a :: ζ) := by
      rw [uWord, hq, backD, Chain.trace_append, Chain.trace_append, Chain.trace_append, htr]
      rw [show (revW c).map (K).head = D.reverse ++ [dartHead X a] from hc.heads_revW]
      simp [ζ]
    have hPnd : (P₀ ++ [dartHead X a]).Nodup := by rw [← htr]; exact ha.1
    have hDnd : (D ++ [dartHead X a]).Nodup := by rw [← hc.heads_eq]; exact hc.nodup
    have hmeet : ∃ v ∈ D, v ∈ P₀ := by
      by_contra hno
      push Not at hno
      apply hnf
      intro v hv hvt
      rw [htr] at hvt
      rcases List.mem_append.mp hvt with h | h
      · exact hno v hv h
      · rw [List.mem_singleton.mp h] at hv
        have := hDnd
        rw [List.nodup_append] at this
        exact this.2.2 _ hv _ (List.mem_singleton_self _) rfl
    have := coupling (ζ := ζ) hPnd hDnd hmeet
    unfold goodInd
    rw [hu1, hu2, ← hP₀len]
    rcases this with h | h
    · rw [if_pos h]; split_ifs <;> norm_num
    · rw [if_pos h]; split_ifs <;> norm_num
  -- assemble
  rw [wexp]
  calc (K).pathProb p₀ fs * (wordWeight c * Ee)
      ≤ (K).pathProb p₀ fs * (dR Δ ^ 2 * (wordWeight c * κ) * Ee) := by
        have hW := wordWeight_nonneg hΔ c
        have hpp := (K).pathProb_nonneg p₀ fs
        have hE := (Real.exp_pos ((c.map fun f => R (dartHead X f)).sum)).le
        have : wordWeight c ≤ dR Δ ^ 2 * (wordWeight c * κ) := by
          have h' : 1 ≤ dR Δ ^ 2 * κ := by
            rw [div_le_iff₀ hd2] at hκ
            · nlinarith
          nlinarith
        gcongr
    _ = dR Δ ^ 2 * ((K).pathProb p₀ fs * (wordWeight c * κ) * Ee *
          ∑ z ∈ words (XDart V E Δ) (mlen fs c), (K).pathProb q z * (K).omega (mlen fs c) q z) := by
        rw [hmass]; ring
    _ = dR Δ ^ 2 * ∑ z ∈ words (XDart V E Δ) (mlen fs c),
          (K).pathProb p₀ fs * (wordWeight c * κ) * (K).pathProb q z *
            (K).omega (mlen fs c) q z * Ee * 1 := by
        rw [mul_sum]
        congr 1
        refine sum_congr rfl fun z _ => ?_
        ring
    _ ≤ dR Δ ^ 2 * ∑ z ∈ words (XDart V E Δ) (mlen fs c),
          (K).pathProb p₀ fs * (wordWeight c * κ) * (K).pathProb q z *
            (K).omega (mlen fs c) q z * Ee *
              (goodInd H pf ps hΔ hinj U p₀ fs c z +
                goodInd H pf ps hΔ hinj U p₀ fs (revW c) z) := by
        gcongr with z _
        · have := (K).pathProb_nonneg p₀ fs
          have := (K).pathProb_nonneg q z
          have := (K).omega_nonneg (mlen fs c) q z
          have := wordWeight_nonneg hΔ c
          have : 0 ≤ κ := le_trans (by positivity) hκ
          positivity
        · exact hcoup z
    _ = dR Δ ^ 2 * ∑ z ∈ words (XDart V E Δ) (mlen fs c),
          (Qv H pf ps hΔ hinj U p₀ R fs c z + Qv H pf ps hΔ hinj U p₀ R fs (revW c) z) := by
        congr 1
        refine sum_congr rfl fun z _ => ?_
        unfold Qv
        rw [hprob c z hc.ne_nil, hprob (revW c) z hrc.ne_nil, hend c hc.ne_nil,
          hend (revW c) hrc.ne_nil, hlen, hP, hPr, hEr]
        ring

/-- **Case (c)**: the cycles avoiding the incoming edge and meeting the older prefix have
charge at most `2 d² (1 − M(R))^{−2}` (this is the statement `CaseCBound` of `Main`). -/
theorem caseCBound : CaseCBound H pf ps hΔ hinj U := by
  classical
  intro R hR hM p₀ hp₀
  have hd := dR_pos hΔ
  set S : List (XDart V E Δ) → Finset (List (XDart V E Δ)) := fun fs =>
    (OCyc H pf ps U ((K).vert (endPos p₀ fs))).filter (ClassC H pf ps hΔ hinj U p₀ fs)
  set Fs := (words (XDart V E Δ) N).filter
    (fun fs => (K).Alive ∅ p₀ fs ∧ (K).pathProb p₀ fs ≠ 0)
  set Qs : List (XDart V E Δ) → List (XDart V E Δ) → ℝ := fun fs c =>
    ∑ z ∈ words (XDart V E Δ) (mlen fs c), Qv H pf ps hΔ hinj U p₀ R fs c z
  -- restrict to histories of positive probability
  have h1 : chargeC H pf ps hΔ hinj U p₀ R =
      ∑ fs ∈ Fs, ∑ c ∈ S fs, (K).pathProb p₀ fs * wexp H pf ps R c := by
    rw [chargeC, charge, sum_filter]
    refine sum_congr rfl fun fs _ => ?_
    by_cases ha : (K).Alive ∅ p₀ fs
    · by_cases hp : (K).pathProb p₀ fs = 0
      · rw [if_pos ha, if_neg (fun h => h.2 hp), hp, zero_mul]
      · rw [if_pos ha, if_pos ⟨ha, hp⟩, mul_sum]
    · rw [if_neg ha, if_neg (fun h => ha h.1)]
  -- coupling and reindexing, per history
  have h2 : ∀ fs ∈ Fs, ∑ c ∈ S fs, (K).pathProb p₀ fs * wexp H pf ps R c ≤
      2 * dR Δ ^ 2 * ∑ c ∈ S fs, Qs fs c := by
    intro fs hfs
    obtain ⟨-, ha, hp⟩ := mem_filter.mp hfs
    calc ∑ c ∈ S fs, (K).pathProb p₀ fs * wexp H pf ps R c
        ≤ ∑ c ∈ S fs, dR Δ ^ 2 * (Qs fs c + Qs fs (revW c)) := by
          refine sum_le_sum fun c hc => ?_
          have := wexp_le_sum_Qv H pf ps hΔ hinj U p₀ R ha hp hc
          rw [sum_add_distrib] at this
          have hlen : mlen fs (revW c) = mlen fs c := by simp [mlen]
          simp only [Qs, hlen]
          exact this
      _ = dR Δ ^ 2 * (∑ c ∈ S fs, Qs fs c + ∑ c ∈ S fs, Qs fs (revW c)) := by
          rw [← mul_sum, sum_add_distrib]
      _ = dR Δ ^ 2 * (∑ c ∈ S fs, Qs fs c + ∑ c ∈ S fs, Qs fs c) := by
          congr 2
          refine sum_nbij' revW revW ?_ ?_ ?_ ?_ ?_
          · intro c hc
            have hcO := (mem_filter.mp hc).1
            have hcI := (mem_OCyc H pf ps).mp hcO
            exact mem_filter.mpr ⟨(mem_OCyc H pf ps).mpr hcI.reverse,
              classC_revW H pf ps hΔ hinj U hcI (mem_filter.mp hc).2⟩
          · intro c hc
            have hcO := (mem_filter.mp hc).1
            have hcI := (mem_OCyc H pf ps).mp hcO
            exact mem_filter.mpr ⟨(mem_OCyc H pf ps).mpr hcI.reverse,
              classC_revW H pf ps hΔ hinj U hcI (mem_filter.mp hc).2⟩
          · intro c _; exact revW_revW c
          · intro c _; exact revW_revW c
          · intro c _; rfl
      _ = 2 * dR Δ ^ 2 * ∑ c ∈ S fs, Qs fs c := by ring
  -- the injection into raw words
  set Dm := Fs.sigma (fun fs => (S fs).sigma (fun c =>
    (words (XDart V E Δ) (mlen fs c)).filter
      (fun z => Good ((K).trace p₀ (uWord p₀ fs c z)) fs.length)))
  have h3 : ∑ fs ∈ Fs, ∑ c ∈ S fs, Qs fs c =
      ∑ y ∈ Dm, Qv H pf ps hΔ hinj U p₀ R y.1 y.2.1 y.2.2 := by
    rw [sum_sigma]
    refine sum_congr rfl fun fs _ => ?_
    rw [sum_sigma]
    refine sum_congr rfl fun c _ => ?_
    simp only [Qs]
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split_ifs with hg
    · rfl
    · simp [Qv, goodInd, if_neg hg]
  have h4 : ∑ y ∈ Dm, Qv H pf ps hΔ hinj U p₀ R y.1 y.2.1 y.2.2 ≤
      ∑ u ∈ words (XDart V E Δ) (2 * N + 1),
        (K).pathProb p₀ u * (K).omega (2 * N + 1) p₀ u * (K).twoF R ∅ p₀ u := by
    refine sum_le_sum_of_injOn' Dm _ (fun y => uWord p₀ y.1 y.2.1 y.2.2) ?_ ?_ _ _ ?_ ?_
    · -- injectivity
      rintro ⟨fs, c, z⟩ hy ⟨fs', c', z'⟩ hy' he
      simp only at he
      obtain ⟨hfs, hy2⟩ := mem_sigma.mp hy
      obtain ⟨hc, hz⟩ := mem_sigma.mp hy2
      obtain ⟨hfs', hy2'⟩ := mem_sigma.mp hy'
      obtain ⟨hc', hz'⟩ := mem_sigma.mp hy2'
      have hg := (mem_filter.mp hz).2
      have hg' := (mem_filter.mp hz').2
      simp only at hg hg'
      rw [he] at hg
      have hlen := good_unique hg hg'
      have hfseq : fs = fs' := by
        have e1 : (uWord p₀ fs c z).take fs.length = fs := by
          simp [uWord, List.append_assoc]
        have e2 : (uWord p₀ fs' c' z').take fs'.length = fs' := by
          simp [uWord, List.append_assoc]
        rw [← e1, ← e2, he, hlen]
      subst hfseq
      have hcI := (mem_OCyc H pf ps).mp (mem_filter.mp hc).1
      have hcI' := (mem_OCyc H pf ps).mp (mem_filter.mp hc').1
      have he' : c ++ (backD (endPos p₀ fs) ++ z) = c' ++ (backD (endPos p₀ fs) ++ z') := by
        have := he
        simp only [uWord, List.append_assoc] at this
        exact List.append_cancel_left this
      have hcc := eq_of_append_eq_cyc H pf ps U hcI hcI' he'
      subst hcc
      have hzz : z = z' := List.append_cancel_left (List.append_cancel_left he')
      subst hzz
      rfl
    · -- membership
      rintro ⟨fs, c, z⟩ hy
      obtain ⟨hfs, hy2⟩ := mem_sigma.mp hy
      obtain ⟨hc, hz⟩ := mem_sigma.mp hy2
      have ha : (K).Alive ∅ p₀ fs := (mem_filter.mp hfs).2.1
      have hcI : IsOCyc H pf ps U ((K).vert (endPos p₀ fs)) c :=
        (mem_OCyc H pf ps).mp (mem_filter.mp hc).1
      have hz' : z.length ≤ mlen fs c := mem_words.mp (mem_filter.mp hz).1
      show uWord p₀ fs c z ∈ words _ _
      have hlf := (K).length_lt_of_alive ha
      simp only [card_empty, Nat.sub_zero] at hlf
      have hlc := length_le_of_isOCyc H pf ps hcI
      have hb : (backD (endPos p₀ fs)).length ≤ 1 := by
        cases endPos p₀ fs <;> simp [backD]
      simp only [mem_words, uWord, List.length_append]
      simp only [mlen] at hz'
      omega
    · -- values
      rintro ⟨fs, c, z⟩ hy
      obtain ⟨hfs, hy2⟩ := mem_sigma.mp hy
      obtain ⟨hc, hz⟩ := mem_sigma.mp hy2
      obtain ⟨-, ha, hp⟩ := mem_filter.mp hfs
      obtain ⟨hcO, hC⟩ := mem_filter.mp hc
      have hcI := (mem_OCyc H pf ps).mp hcO
      have hg : Good ((K).trace p₀ (uWord p₀ fs c z)) fs.length := (mem_filter.mp hz).2
      have hz' : z.length ≤ mlen fs c := mem_words.mp (mem_filter.mp hz).1
      have hfs0 : fs ≠ [] := by
        rintro rfl; exact hC.2 (fresh_nil H pf ps hΔ hinj U p₀ hcI)
      have hq := endPos_eq_inr_getLast p₀ hfs0
      simp only
      unfold Qv goodInd
      rw [if_pos hg, mul_one]
      have hlf := (K).length_lt_of_alive ha
      simp only [card_empty, Nat.sub_zero] at hlf
      have hlc := length_le_of_isOCyc H pf ps hcI
      -- the end factors agree
      have hom : (K).omega (mlen fs c) (endPos p₀ (fs ++ c ++ backD (endPos p₀ fs))) z =
          (K).omega (2 * N + 1) p₀ (uWord p₀ fs c z) := by
        unfold Chain.omega
        have hep : endPos p₀ (uWord p₀ fs c z) =
            endPos (endPos p₀ (fs ++ c ++ backD (endPos p₀ fs))) z := endPos_append _ _ _
        rw [hep, uWord]
        have hiff : z.length < mlen fs c ↔
            (fs ++ c ++ backD (endPos p₀ fs) ++ z).length < 2 * N + 1 := by
          simp only [mlen, List.length_append, hq, backD, List.length_singleton]
          omega
        by_cases hlt : z.length < mlen fs c
        · rw [if_pos hlt, if_pos (hiff.mp hlt)]
        · rw [if_neg hlt, if_neg (fun h => hlt (hiff.mpr h))]
      rw [hom]
      have hE := exp_sum_heads_le_twoF H pf ps hΔ hinj U hR ha hcI hC.2
        (backD (endPos p₀ fs) ++ z)
      rw [← List.append_assoc] at hE
      have := (K).pathProb_nonneg p₀ (uWord p₀ fs c z)
      have := (K).omega_nonneg (2 * N + 1) p₀ (uWord p₀ fs c z)
      rw [uWord] at *
      gcongr
    · intro u _
      have := (K).pathProb_nonneg p₀ u
      have := (K).omega_nonneg (2 * N + 1) p₀ u
      have := (K).twoF_pos hR ∅ p₀ u
      positivity
  have h5 : ∑ u ∈ words (XDart V E Δ) (2 * N + 1),
      (K).pathProb p₀ u * (K).omega (2 * N + 1) p₀ u * (K).twoF R ∅ p₀ u ≤
        ((1 - (K).M R)⁻¹) ^ 2 := by
    rw [← (K).rawE_eq_sum]
    exact (K).rawE_twoF_le_sq hR hM _ hp₀
  -- assemble
  have hQ0 : ∀ fs, 0 ≤ ∑ c ∈ S fs, Qs fs c := fun fs =>
    sum_nonneg fun c _ => sum_nonneg fun z _ => Qv_nonneg H pf ps hΔ hinj U p₀ R fs c z
  rw [h1]
  calc ∑ fs ∈ Fs, ∑ c ∈ S fs, (K).pathProb p₀ fs * wexp H pf ps R c
      ≤ ∑ fs ∈ Fs, 2 * dR Δ ^ 2 * ∑ c ∈ S fs, Qs fs c := sum_le_sum h2
    _ = 2 * dR Δ ^ 2 * ∑ y ∈ Dm, Qv H pf ps hΔ hinj U p₀ R y.1 y.2.1 y.2.2 := by
        rw [← mul_sum, h3]
    _ ≤ 2 * dR Δ ^ 2 * ((1 - (K).M R)⁻¹) ^ 2 := by
        gcongr
        exact h4.trans h5

/-- **The walk-norm estimate (3)** (Section 1.3): for the proposal on the port expansion, for
every nonnegative `R` with `M(R) < 1`, `M(r_R) ≤ C_Δ (1 − M(R))^{−2}` with the explicit constant
`C_Δ = 3d (1 + K_B) + 2d² (1/2 + K_B)`, `K_B = d (d + (d+1)/(d−1))` (`C_3 = 150`).  Here `d = Δ − 1`
and `Δ ≥ 3` is assumed (the constant involves `1/(d − 1)`; degrees `≤ 2` are trivial in the paper). -/
theorem walkNorm (hΔ3 : 3 ≤ Δ) (R : V × Fin Δ → ℝ) (hR : ∀ v, 0 ≤ R v) (hM : (K).M R < 1) :
    (K).M (rR H pf ps U R) ≤ constWalk Δ * ((1 - (K).M R)⁻¹) ^ 2 :=
  walkNorm_of_caseC H pf ps hΔ hinj U hΔ3 (caseCBound H pf ps hΔ hinj U) R hR hM

/-- **`M` also bounds the supremum norm**: `r_R(x) ≤ C_Δ (1 − M(R))^{−2}` at every residual port. -/
theorem rR_le (hΔ3 : 3 ≤ Δ) (R : V × Fin Δ → ℝ) (hR : ∀ v, 0 ≤ R v) (hM : (K).M R < 1)
    {x : V × Fin Δ} (hx : x ∈ U) : rR H pf ps U R x ≤ constWalk Δ * ((1 - (K).M R)⁻¹) ^ 2 :=
  rR_le_of_caseC H pf ps hΔ hinj U hΔ3 (caseCBound H pf ps hΔ hinj U) R hR hM hx

/-! ### The port expansion of a simple graph -/

section SimpleGraph

variable {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] {G : SimpleGraph V₀} [DecidableRel G.Adj]

/-- **The walk-norm estimate (3) on the port expansion `G̃` of a simple graph** of maximum degree
at most `Δ` (`Δ ≥ 3`), for every residual port set `U`: if `M(R) < 1` then
`M(r_R) ≤ C_Δ (1 − M(R))^{−2}`. -/
theorem portExpansion_walkNorm (t : Sym2 V₀ → ℝ) (Pa : PortAssignment G Δ) (hΔ3 : 3 ≤ Δ)
    (U : Finset (V₀ × Fin Δ)) (R : V₀ × Fin Δ → ℝ) (hR : ∀ v, 0 ≤ R v)
    (hM : (propChain (ofSimpleGraph G t) (portFst Pa) (portSnd Pa) (by omega)
      (endPort_injective t Pa) U).M R < 1) :
    (propChain (ofSimpleGraph G t) (portFst Pa) (portSnd Pa) (by omega)
      (endPort_injective t Pa) U).M (rR (ofSimpleGraph G t) (portFst Pa) (portSnd Pa) U R) ≤
      constWalk Δ * ((1 - (propChain (ofSimpleGraph G t) (portFst Pa) (portSnd Pa) (by omega)
        (endPort_injective t Pa) U).M R)⁻¹) ^ 2 :=
  walkNorm _ _ _ _ _ U hΔ3 R hR hM

end SimpleGraph

end CriticalCounting.Ising.WalkNorm
