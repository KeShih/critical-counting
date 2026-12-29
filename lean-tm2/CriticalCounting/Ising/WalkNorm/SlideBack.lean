import CriticalCounting.Ising.WalkNorm.Charges

/-!
# The slide-back charge for cycles using the incoming edge

Step (v) of the proof of the walk-norm estimate (3) (Section 1.3 of *Critical Ising and Hard-Core
Counting: compact self-contained proof*):

> For a cycle using the incoming edge, slide backward along the maximal earlier run following that
> cycle until a root with no incoming edge on the cycle. For a fixed anchor, a run of `j` steps
> contains at least `⌊j/Δ⌋ − 1` complete external-to-external transits. It therefore has
> probability at most `C_Δ d^{−⌊j/Δ⌋}`. Summing over the two directions and all `j` multiplies the
> anchor charge by a constant. The exponential weight is independent of the anchor.

Let the walk be at a history `fs = gs ++ s` and let `c` (rooted at the current vertex) enter it
through the incoming dart.  Split off the maximal common suffix `s` of `fs` and `c`
(`c = t ++ s`): the anchor is the history `gs`, the re-rooted cycle `c' = s ++ t` starts with the
run `s` that the walk followed, and by maximality `c'` does not end with the anchor's incoming
dart.  Hence `(gs, c')` is a first-return or a class-C pair, and `(fs, c) ↦ (gs, c', |s|)` is
injective.  The run has probability `pathProb(gs-position, s) ≤ d · w(s)`, and along any
nonbacktracking word `∑_j w(first j darts) ≤ d + (d+1)/(d−1)` (`prefSum_le`).

## Main result

* `chargeB_le`: `chargeB ≤ d (d + (d+1)/(d−1)) · (chargeF + chargeC)` for `Δ ≥ 3`.

## Deviations

* Instead of counting complete external transits (`⌊j/Δ⌋ − 1` of them, each of probability
  exactly `1/d`), the run probability is bounded by `d · w(run)` (word telescoping) and the sum
  over run lengths by `prefSum_le` (internal runs have length at most `d`).  Only one direction
  needs to be summed: the cycle orientation is fixed by the walk.  The constant is
  `d (d + (d+1)/(d−1))`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Ising.WalkNorm

open CriticalCounting.Ising.Proposal WeightedMultigraph

/-- Splitting off a maximal common suffix. -/
lemma split_max {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (gs t s : List α), gs.length = n →
      ∃ gs' t' s', gs ++ s = gs' ++ s' ∧ t ++ s = t' ++ s' ∧ s.length ≤ s'.length ∧
        (gs' = [] ∨ t' = [] ∨ gs'.getLast? ≠ t'.getLast?) := by
  intro n
  induction n with
  | zero =>
    intro gs t s hn
    exact ⟨gs, t, s, rfl, rfl, le_rfl, Or.inl (List.eq_nil_of_length_eq_zero hn)⟩
  | succ n ih =>
    intro gs t s hn
    have hgs : gs ≠ [] := by rintro rfl; simp at hn
    rcases eq_or_ne t [] with ht | ht
    · exact ⟨gs, t, s, rfl, rfl, le_rfl, Or.inr (Or.inl ht)⟩
    by_cases hab : gs.getLast hgs = t.getLast ht
    · obtain ⟨gs', t', s', h1, h2, h3, h4⟩ :=
        ih gs.dropLast t.dropLast (gs.getLast hgs :: s) (by simp [hn])
      refine ⟨gs', t', s', ?_, ?_, ?_, h4⟩
      · rw [← h1]; conv_lhs => rw [← List.dropLast_append_getLast hgs]
        simp
      · rw [← h2, hab]; conv_lhs => rw [← List.dropLast_append_getLast ht]
        simp
      · simp at h3; omega
    · refine ⟨gs, t, s, rfl, rfl, le_rfl, Or.inr (Or.inr ?_)⟩
      rw [List.getLast?_eq_some_getLast hgs, List.getLast?_eq_some_getLast ht]
      exact fun h => hab (Option.some.inj h)

lemma dropLast_append_getLast?_toList {α : Type*} (l : List α) :
    l.dropLast ++ l.getLast?.toList = l := by
  rcases eq_or_ne l [] with h | h
  · simp [h]
  · rw [List.getLast?_eq_some_getLast h]
    exact List.dropLast_append_getLast h

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ) (hΔ : 2 ≤ Δ)
  (hinj : Function.Injective (H.endPort pf ps)) (U : Finset (V × Fin Δ))

local notation "K" => propChain H pf ps hΔ hinj U
local notation "N" => Fintype.card (V × Fin Δ)

lemma alive_of_append {A : Finset (V × Fin Δ)} {p : (V × Fin Δ) ⊕ XDart V E Δ}
    {fs gs : List (XDart V E Δ)} (h : (K).Alive A p (fs ++ gs)) : (K).Alive A p fs := by
  refine ⟨?_, fun v hv => h.2 v (by rw [List.map_append]; exact List.mem_append_left _ hv)⟩
  have := h.1
  rw [Chain.trace_append] at this
  exact (List.nodup_append.mp this).1

lemma law_ne_zero_of_pathProb_append_ne_zero {p : (V × Fin Δ) ⊕ XDart V E Δ}
    {gs : List (XDart V E Δ)} {f : XDart V E Δ} {s : List (XDart V E Δ)}
    (h : (K).pathProb p (gs ++ f :: s) ≠ 0) : (K).law (endPos p gs) f ≠ 0 := by
  rw [(K).pathProb_append, Chain.pathProb_cons] at h
  intro h0
  rw [h0] at h
  simp at h

/-- The sum of run probabilities along a fixed oriented cycle, from any position. -/
lemma sum_run_le (hΔ3 : 3 ≤ Δ) (q : (V × Fin Δ) ⊕ XDart V E Δ) (c : List (XDart V E Δ))
    (hch : c.IsChain (Link H pf ps)) :
    ∑ j ∈ range (c.length - 1), (K).pathProb q (c.take (j + 1)) ≤ dR Δ * (dR Δ + sExt Δ) := by
  have hd := dR_pos hΔ
  calc ∑ j ∈ range (c.length - 1), (K).pathProb q (c.take (j + 1))
      ≤ ∑ j ∈ range c.length, dR Δ * wordWeight (c.take (j + 1)) := by
        refine (sum_le_sum fun j _ => pathProb_le H pf ps hΔ hinj U q _).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.sub_le _ _))
          (fun j _ _ => mul_nonneg hd.le (wordWeight_nonneg hΔ _))
    _ = dR Δ * prefSum c := by rw [prefSum_eq_sum, mul_sum]
    _ ≤ dR Δ * (dR Δ + sExt Δ) := by
        gcongr
        exact prefSum_le H pf ps hΔ3 c hch

open Classical in
/-- **Slide-back charge (step (v)).** The cycles entering the current vertex through the incoming
dart are charged to their anchors, with a geometric factor:
`chargeB ≤ d (d + (d+1)/(d−1)) (chargeF + chargeC)`. -/
theorem chargeB_le (hΔ3 : 3 ≤ Δ) (p₀ : (V × Fin Δ) ⊕ XDart V E Δ) (R : V × Fin Δ → ℝ) :
    chargeB H pf ps hΔ hinj U p₀ R ≤ dR Δ * (dR Δ + sExt Δ) *
      (chargeF H pf ps hΔ hinj U p₀ R + chargeC H pf ps hΔ hinj U p₀ R) := by
  have hd := dR_pos hΔ
  set KB := dR Δ * (dR Δ + sExt Δ)
  have hKB : 0 ≤ KB := by
    have : 0 ≤ sExt Δ := div_nonneg (by linarith) (by
      have : (2 : ℝ) ≤ dR Δ := by unfold dR; exact_mod_cast (show 2 ≤ Δ - 1 by omega)
      linarith)
    positivity
  set x : List (XDart V E Δ) → V × Fin Δ := fun fs => (K).vert (endPos p₀ fs)
  set q : List (XDart V E Δ) → (V × Fin Δ) ⊕ XDart V E Δ := fun fs => endPos p₀ fs
  -- the domain
  set Dm := ((words (XDart V E Δ) N).filter
    (fun fs => (K).Alive ∅ p₀ fs ∧ (K).pathProb p₀ fs ≠ 0)).sigma
      (fun fs => (OCyc H pf ps U (x fs)).filter (ClassB fs))
  have hB : chargeB H pf ps hΔ hinj U p₀ R =
      ∑ y ∈ Dm, (K).pathProb p₀ y.1 * wexp H pf ps R y.2 := by
    rw [chargeB, charge, sum_sigma, sum_filter]
    refine sum_congr rfl fun fs _ => ?_
    by_cases ha : (K).Alive ∅ p₀ fs
    · by_cases hp : (K).pathProb p₀ fs = 0
      · rw [if_pos ha, if_neg (fun h => h.2 hp), hp, zero_mul]
      · rw [if_pos ha, if_pos ⟨ha, hp⟩, mul_sum]
    · rw [if_neg ha, if_neg (fun h => ha h.1)]
  -- the target
  set inner : List (XDart V E Δ) → Finset ((_ : List (XDart V E Δ)) × ℕ) := fun gs =>
    ((OCyc H pf ps U (x gs)).filter
      (fun c => ClassF H pf ps hΔ hinj U p₀ gs c ∨ ClassC H pf ps hΔ hinj U p₀ gs c)).sigma
        (fun c => range (c.length - 1))
  set Tg := ((words (XDart V E Δ) N).filter ((K).Alive ∅ p₀)).sigma inner
  set hv : ((_ : List (XDart V E Δ)) × (_ : List (XDart V E Δ)) × ℕ) → ℝ := fun z =>
    (K).pathProb p₀ z.1 * (K).pathProb (q z.1) (z.2.1.take (z.2.2 + 1)) * wexp H pf ps R z.2.1
  -- the split functions
  choose G T S hsplit using fun (fs c : List (XDart V E Δ)) =>
    split_max fs.dropLast.length fs.dropLast c.dropLast fs.getLast?.toList rfl
  set φ : ((_ : List (XDart V E Δ)) × List (XDart V E Δ)) →
      ((_ : List (XDart V E Δ)) × (_ : List (XDart V E Δ)) × ℕ) := fun y =>
    ⟨G y.1 y.2, ⟨S y.1 y.2 ++ T y.1 y.2, (S y.1 y.2).length - 1⟩⟩
  -- facts about the split on the domain
  have facts : ∀ y ∈ Dm, y.1 = G y.1 y.2 ++ S y.1 y.2 ∧ y.2 = T y.1 y.2 ++ S y.1 y.2 ∧
      S y.1 y.2 ≠ [] ∧ T y.1 y.2 ≠ [] := by
    rintro ⟨fs, c⟩ hy
    obtain ⟨hfs, hc⟩ := mem_sigma.mp hy
    obtain ⟨-, ha, hp⟩ := mem_filter.mp hfs
    obtain ⟨hcO, hne, hlast⟩ := mem_filter.mp hc
    dsimp only at ha hp hcO hne hlast
    have hcI := (mem_OCyc H pf ps).mp hcO
    obtain ⟨h1, h2, h3, -⟩ := hsplit fs c
    dsimp only
    generalize G fs c = gs at h1 ⊢
    generalize S fs c = s at h1 h2 h3 ⊢
    generalize T fs c = t at h2 ⊢
    have e1 : fs = gs ++ s := by rw [← h1, dropLast_append_getLast?_toList]
    have e2 : c = t ++ s := by rw [← h2, ← hlast, dropLast_append_getLast?_toList]
    have hS : s ≠ [] := by
      rintro rfl
      rw [List.getLast?_eq_some_getLast hne] at h3
      simp at h3
    refine ⟨e1, e2, hS, ?_⟩
    rintro rfl
    rw [List.nil_append] at e2
    subst e2
    obtain ⟨f, s', rfl⟩ := List.exists_cons_of_ne_nil hS
    subst e1
    have hlaw := law_ne_zero_of_pathProb_append_ne_zero H pf ps hΔ hinj U hp
    have htail := (tail_of_law_ne_zero H pf ps hΔ hinj U hlaw).1
    have hroot : dartTail (H.expand Δ pf ps) f = x (gs ++ f :: s') := hcI.tail_head
    have hlastx := hcI.head_getLast
    have hnd := ha.1
    rw [Chain.trace_append, List.nodup_append] at hnd
    refine hnd.2.2 _ ((K).vert_endPos_mem_trace p₀ gs) _
      (List.mem_map_of_mem (f := (K).head) (List.getLast_mem hS)) ?_
    show (K).vert (endPos p₀ gs) = dartHead (H.expand Δ pf ps) ((f :: s').getLast hS)
    rw [← htail, hroot, ← hlastx]
  -- the map lands in the target
  have hmaps : ∀ y ∈ Dm, φ y ∈ Tg := by
    rintro ⟨fs, c⟩ hy
    obtain ⟨e1, e2, hS, hT⟩ := facts ⟨fs, c⟩ hy
    obtain ⟨hfs, hc⟩ := mem_sigma.mp hy
    obtain ⟨hw, ha, hp⟩ := mem_filter.mp hfs
    obtain ⟨hcO, hne, hlast⟩ := mem_filter.mp hc
    obtain ⟨-, -, -, hmax⟩ := hsplit fs c
    dsimp only at e1 e2 hS hT hw ha hp hcO hne hlast
    have hcI := (mem_OCyc H pf ps).mp hcO
    show (⟨G fs c, ⟨S fs c ++ T fs c, (S fs c).length - 1⟩⟩ :
      (_ : List (XDart V E Δ)) × (_ : List (XDart V E Δ)) × ℕ) ∈ Tg
    generalize G fs c = gs at e1 hmax ⊢
    generalize S fs c = s at e1 e2 hS ⊢
    generalize T fs c = t at e2 hT hmax ⊢
    have hrot : (c.rotate t.length) = s ++ t := by rw [e2, List.rotate_append_length_eq]
    have hc' : IsOCyc H pf ps U (dartHead (H.expand Δ pf ps) (t.getLast hT)) (s ++ t) := by
      have := hcI.rotate t.length
      rw [hrot] at this
      refine this _ ?_
      rw [List.getLast?_append_of_ne_nil _ hT, List.getLast?_eq_some_getLast hT]
      exact Option.mem_def.mpr rfl
    obtain ⟨f, s', rfl⟩ := List.exists_cons_of_ne_nil hS
    have hp' : (K).pathProb p₀ (gs ++ f :: s') ≠ 0 := by rw [← e1]; exact hp
    have hlaw := law_ne_zero_of_pathProb_append_ne_zero H pf ps hΔ hinj U hp'
    obtain ⟨htail, hnb⟩ := tail_of_law_ne_zero H pf ps hΔ hinj U hlaw
    have hy : dartHead (H.expand Δ pf ps) (t.getLast hT) = x gs := by
      have := hc'.tail_head
      exact this.symm.trans htail
    rw [hy] at hc'
    have hfol : Followable (q gs) ((f :: s') ++ t) := by
      intro e he f' hf'
      have hh : ((f :: s') ++ t).head? = some f := rfl
      rw [hh] at hf'
      cases hf'
      exact hnb e he
    have halive : (K).Alive ∅ p₀ gs := alive_of_append H pf ps hΔ hinj U (e1 ▸ ha)
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_words.mpr ?_, halive⟩, mem_sigma.mpr ⟨?_, ?_⟩⟩
    · dsimp only
      have := (mem_words.mp hw); rw [e1, List.length_append] at this; omega
    · refine mem_filter.mpr ⟨(mem_OCyc H pf ps).mpr hc', ?_⟩
      by_cases hfr : Fresh H pf ps hΔ hinj U p₀ gs ((f :: s') ++ t)
      · exact Or.inl ⟨hfol, hfr⟩
      · right
        have hgs : gs ≠ [] := by
          rintro rfl
          exact hfr (fresh_nil H pf ps hΔ hinj U p₀ hc')
        refine ⟨⟨gs.getLast hgs, endPos_eq_inr_getLast p₀ hgs,
          hfol _ (endPos_eq_inr_getLast p₀ hgs), ?_⟩, hfr⟩
        intro l hl
        rw [List.getLast?_append_of_ne_nil _ hT] at hl
        rcases hmax with h | h | h
        · exact absurd h hgs
        · exact absurd h hT
        · intro hlb
          apply h
          rw [List.getLast?_eq_some_getLast hgs, ← hlb]
          exact (Option.mem_def.mp hl).symm
    · simp only [mem_range, List.length_append, List.length_cons]
      have := List.length_pos_of_ne_nil hT
      omega
  -- dominated values
  have hvals : ∀ y ∈ Dm, (K).pathProb p₀ y.1 * wexp H pf ps R y.2 ≤ hv (φ y) := by
    rintro ⟨fs, c⟩ hy
    obtain ⟨e1, e2, hS, hT⟩ := facts ⟨fs, c⟩ hy
    dsimp only at e1 e2 hS hT
    show (K).pathProb p₀ fs * wexp H pf ps R c ≤ (K).pathProb p₀ (G fs c) *
      (K).pathProb (endPos p₀ (G fs c)) ((S fs c ++ T fs c).take ((S fs c).length - 1 + 1)) *
        wexp H pf ps R (S fs c ++ T fs c)
    generalize G fs c = gs at e1 ⊢
    generalize S fs c = s at e1 e2 hS ⊢
    generalize T fs c = t at e2 hT ⊢
    have htake : (s ++ t).take (s.length - 1 + 1) = s := by
      have := List.length_pos_of_ne_nil hS
      rw [Nat.sub_add_cancel this, List.take_left]
    rw [htake]
    have hw : wexp H pf ps R c = wexp H pf ps R (s ++ t) := by
      rw [e2, ← List.rotate_append_length_eq, wexp_rotate]
    rw [hw, e1, (K).pathProb_append]
  -- injectivity
  have hinjφ : Set.InjOn φ Dm := by
    intro y hy y' hy' hφ
    obtain ⟨e1, e2, hS, -⟩ := facts y hy
    obtain ⟨e1', e2', hS', -⟩ := facts y' hy'
    have hpsi : ∀ z ∈ Dm, z = ⟨(φ z).1 ++ (φ z).2.1.take ((φ z).2.2 + 1),
        (φ z).2.1.drop ((φ z).2.2 + 1) ++ (φ z).2.1.take ((φ z).2.2 + 1)⟩ := by
      rintro ⟨fs, c⟩ hz
      obtain ⟨f1, f2, f3, -⟩ := facts ⟨fs, c⟩ hz
      simp only at f1 f2
      simp only [φ]
      have hl := List.length_pos_of_ne_nil f3
      rw [Nat.sub_add_cancel hl, List.take_left, List.drop_left, ← f1, ← f2]
    rw [hpsi y hy, hpsi y' hy', hφ]
  -- sum over the target
  have hT : ∑ z ∈ Tg, hv z ≤ KB *
      (chargeF H pf ps hΔ hinj U p₀ R + chargeC H pf ps hΔ hinj U p₀ R) := by
    rw [chargeF, chargeC, charge, charge, ← sum_add_distrib, mul_sum, sum_sigma, sum_filter]
    refine sum_le_sum fun gs _ => ?_
    split_ifs with ha
    · rw [sum_sigma]
      have hp := (K).pathProb_nonneg p₀ gs
      calc ∑ c ∈ (OCyc H pf ps U (x gs)).filter
              (fun c => ClassF H pf ps hΔ hinj U p₀ gs c ∨ ClassC H pf ps hΔ hinj U p₀ gs c),
            ∑ j ∈ range (c.length - 1), hv ⟨gs, ⟨c, j⟩⟩
          ≤ ∑ c ∈ (OCyc H pf ps U (x gs)).filter
              (fun c => ClassF H pf ps hΔ hinj U p₀ gs c ∨ ClassC H pf ps hΔ hinj U p₀ gs c),
            (K).pathProb p₀ gs * KB * wexp H pf ps R c := by
            refine sum_le_sum fun c hc => ?_
            have hcI := (mem_OCyc H pf ps).mp (mem_filter.mp hc).1
            simp only [hv]
            rw [← sum_mul, ← mul_sum]
            have := sum_run_le H pf ps hΔ hinj U hΔ3 (q gs) c hcI.chain'
            have hw := wexp_nonneg H pf ps hΔ R c
            gcongr
        _ ≤ (K).pathProb p₀ gs * KB *
            (∑ c ∈ (OCyc H pf ps U (x gs)).filter (ClassF H pf ps hΔ hinj U p₀ gs),
              wexp H pf ps R c +
             ∑ c ∈ (OCyc H pf ps U (x gs)).filter (ClassC H pf ps hΔ hinj U p₀ gs),
              wexp H pf ps R c) := by
            rw [← mul_sum]
            gcongr
            refine (sum_le_two _ _ (fun c _ => wexp_nonneg H pf ps hΔ R c) _ _
              (fun c hc => (mem_filter.mp hc).2)).trans ?_
            refine add_le_add ?_ ?_ <;>
            · refine sum_le_sum_of_subset_of_nonneg ?_ (fun c _ _ => wexp_nonneg H pf ps hΔ R c)
              intro c hc
              simp only [mem_filter] at hc ⊢
              exact ⟨hc.1.1, hc.2⟩
        _ = KB * ((K).pathProb p₀ gs *
              ∑ c ∈ (OCyc H pf ps U (x gs)).filter (ClassF H pf ps hΔ hinj U p₀ gs),
                wexp H pf ps R c +
            (K).pathProb p₀ gs *
              ∑ c ∈ (OCyc H pf ps U (x gs)).filter (ClassC H pf ps hΔ hinj U p₀ gs),
                wexp H pf ps R c) := by ring
        _ = _ := rfl
    · simp
  rw [hB]
  calc ∑ y ∈ Dm, (K).pathProb p₀ y.1 * wexp H pf ps R y.2 ≤ ∑ z ∈ Tg, hv z :=
        sum_le_sum_of_injOn' Dm Tg φ hinjφ hmaps _ _ hvals (fun z _ =>
          mul_nonneg (mul_nonneg ((K).pathProb_nonneg _ _) ((K).pathProb_nonneg _ _))
            (wexp_nonneg H pf ps hΔ R _))
    _ ≤ _ := hT

end CriticalCounting.Ising.WalkNorm
