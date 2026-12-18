import CriticalCounting.Walks.Prop31.Geom.Words
import CriticalCounting.Walks.Prop31.Geom.Hazard

/-!
# Away/Kraft: prefix-free families of walks are charged by the window hazard

Lane L14 of the Prop 3.1 campaign (paper §9.3, blueprint B4 §5, review R-B4b).

Paper (`critical-counting-walks.tex`, §9.3, "Accounting for rows away from the fixed point"):

> If failure occurs at a neighbor erased earlier in a slot order, append the edge to the
> responsible pivot, or stop sooner at a repeat or an earlier pivot already reached. The appended
> step cannot reverse the preceding edge, since the responsible pivot departed by another slot.
> This costs at most a constant factor and gives the same classification. [...]
> For each retreat length these remaining paths are prefix-free since they stop at the first such
> pivot.

Both uses (the probe classification B4.3.2 and (eq:twohazards) B4.3.5) bound the `d^{-length}`
weight of a **prefix-free** family of nonreversing walks, each of which contains a repeat, by the
window hazard `r(b, W)` (L3's `Geom.hz`: the probability that the raw walk from the state `b` dies
or repeats a vertex within `W` steps). This file proves that general fact.

## Conventions
Lists are head first (as L3's `ext`, `SP`): a walk extending the state `b` is a list `f` with
`b <:+ f`; a prefix of the walk is a suffix of the list. A family `F` is *prefix-free* (`PFree`)
if `f <:+ f'` forces `f = f'` inside `F`. `nxt F m` is the set of vertices `u` with `u :: m <:+ f`
for some `f ∈ F` (the branching of the trie of `F` at `m`).

## Results
* `kraft`: if every walk extends `b`, `F` is prefix-free and the trie branches at most `d` times
  at every node above `b`, then `Σ_{f ∈ F} d^{-(|f| - |b|)} ≤ 1`.
* `hz_succ`: the one-step recursion `r(b, W+1) = 1 - |step b|/d + (1/d) Σ_{b' ∈ step b} r(b', W)`
  (directed states, `|b| ≥ 2`).
* `hz_eq_sum`, `hz_le_succ`: `r(b, W) = Σ_{t<W} Σ_{l ∈ ext t b} d^{-t} (1 - |step l|/d)`, and `r`
  is nondecreasing in the window.
* **`pf_le_hz`**: a prefix-free family of nonreversing `H`-walks extending a directed simple state
  `b`, each of length `≤ |b| + W` and containing a repeated vertex, has
  `Σ_{f ∈ F} d^{-(|f| - |b|)} ≤ r(b, W)` (graphs of maximum degree `≤ d + 1`).

## Deviations
None (this is the implicit "prefix-free ⇒ raw probability" step of the paper, made explicit).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry
  CriticalCounting.Walks.Prop31.Geom

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Kraft's inequality for tries of lists -/

/-- A prefix-free family of head-first lists. -/
def PFree (F : Finset (List V)) : Prop := ∀ f ∈ F, ∀ f' ∈ F, f <:+ f' → f = f'

/-- The branching of the trie of `F` at the node `m`. -/
def nxt (F : Finset (List V)) (m : List V) : Finset V :=
  univ.filter fun u => ∃ f ∈ F, (u :: m) <:+ f

lemma mem_nxt {F : Finset (List V)} {m : List V} {u : V} :
    u ∈ nxt F m ↔ ∃ f ∈ F, (u :: m) <:+ f := by
  simp [nxt]

lemma nxt_mono {F F' : Finset (List V)} (h : F ⊆ F') (m : List V) : nxt F m ⊆ nxt F' m :=
  fun u hu => by
    obtain ⟨f, hf, hs⟩ := mem_nxt.1 hu
    exact mem_nxt.2 ⟨f, h hf, hs⟩

lemma PFree.mono {F F' : Finset (List V)} (h : F ⊆ F') (hF : PFree F') : PFree F :=
  fun f hf f' hf' hs => hF f (h hf) f' (h hf') hs

/-- A proper extension of `b` passes through some `u :: b`. -/
lemma exists_cons_suffix {b f : List V} (h : b <:+ f) (hne : b ≠ f) : ∃ u, (u :: b) <:+ f := by
  obtain ⟨e, rfl⟩ := h
  have he : e ≠ [] := by rintro rfl; exact hne rfl
  refine ⟨e.getLast he, e.dropLast, ?_⟩
  conv_rhs => rw [← List.dropLast_append_getLast he]
  simp

/-- The vertex following `b` along `f` is unique. -/
lemma cons_suffix_unique {b f : List V} {u u' : V} (h : (u :: b) <:+ f) (h' : (u' :: b) <:+ f) :
    u = u' := by
  have := (List.suffix_of_suffix_length_le h h' (by simp)).eq_of_length (by simp)
  exact (List.cons.inj this).1

/-- Split a sum over a family of proper extensions of `b` according to the next vertex. -/
lemma sum_split_nxt {M : Type*} [AddCommMonoid M] {F : Finset (List V)} {b : List V}
    (hF : ∀ f ∈ F, b <:+ f ∧ b ≠ f) (g : List V → M) :
    ∑ f ∈ F, g f = ∑ u ∈ nxt F b, ∑ f ∈ F.filter (fun f => (u :: b) <:+ f), g f := by
  symm
  rw [sum_comm' (t' := F) (s' := fun f => (nxt F b).filter fun u => (u :: b) <:+ f)]
  · refine sum_congr rfl fun f hf => ?_
    obtain ⟨u, hu⟩ := exists_cons_suffix (hF f hf).1 (hF f hf).2
    have : (nxt F b).filter (fun u => (u :: b) <:+ f) = {u} := by
      ext u'
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨-, h'⟩; exact cons_suffix_unique h' hu
      · rintro rfl; exact ⟨mem_nxt.2 ⟨f, hf, hu⟩, hu⟩
    rw [this, sum_singleton]
  · intro u f
    simp only [mem_filter]
    constructor
    · rintro ⟨hu, hf, hs⟩; exact ⟨⟨hu, hs⟩, hf⟩
    · rintro ⟨⟨hu, hs⟩, hf⟩; exact ⟨hu, hf, hs⟩

/-- **Kraft's inequality**: a prefix-free family of extensions of `b` whose trie branches at most
`d` times at every node has `Σ_f d^{-(|f| - |b|)} ≤ 1`. -/
theorem kraft {d : ℕ} (hd : 0 < d) :
    ∀ (n : ℕ) (b : List V) (F : Finset (List V)),
      (∀ f ∈ F, b <:+ f ∧ f.length ≤ b.length + n) → PFree F →
      (∀ m, b <:+ m → (nxt F m).card ≤ d) →
      ∑ f ∈ F, (((d : ℝ) ^ (f.length - b.length))⁻¹) ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  intro n
  induction n with
  | zero =>
    intro b F hF _ _
    have hsub : F ⊆ {b} := fun f hf => by
      have := (hF f hf).1.eq_of_length (by have := (hF f hf).1.length_le; have := (hF f hf).2; omega)
      simp [this]
    calc ∑ f ∈ F, (((d : ℝ) ^ (f.length - b.length))⁻¹)
        ≤ ∑ f ∈ ({b} : Finset (List V)), (((d : ℝ) ^ (f.length - b.length))⁻¹) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | succ n ih =>
    intro b F hF hpf hbr
    by_cases hb : b ∈ F
    · have hsub : F ⊆ {b} := fun f hf => by
        rw [mem_singleton]; exact (hpf b hb f hf (hF f hf).1).symm
      calc ∑ f ∈ F, (((d : ℝ) ^ (f.length - b.length))⁻¹)
          ≤ ∑ f ∈ ({b} : Finset (List V)), (((d : ℝ) ^ (f.length - b.length))⁻¹) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = 1 := by simp
    · have hne : ∀ f ∈ F, b <:+ f ∧ b ≠ f := fun f hf =>
        ⟨(hF f hf).1, fun h => hb (h ▸ hf)⟩
      rw [sum_split_nxt hne]
      have hu : ∀ u ∈ nxt F b, ∑ f ∈ F.filter (fun f => (u :: b) <:+ f),
          (((d : ℝ) ^ (f.length - b.length))⁻¹) ≤ (d : ℝ)⁻¹ := by
        intro u _
        set Fu := F.filter (fun f => (u :: b) <:+ f)
        have h1 := ih (u :: b) Fu
          (fun f hf => by
            obtain ⟨hfF, hs⟩ := mem_filter.1 hf
            exact ⟨hs, by have := (hF f hfF).2; simp; omega⟩)
          (hpf.mono (filter_subset _ _))
          (fun m hm => (card_le_card (nxt_mono (filter_subset _ _) m)).trans
            (hbr m ((List.suffix_cons u b).trans hm)))
        calc ∑ f ∈ Fu, (((d : ℝ) ^ (f.length - b.length))⁻¹)
            = ∑ f ∈ Fu, (d : ℝ)⁻¹ * (((d : ℝ) ^ (f.length - (u :: b).length))⁻¹) := by
              refine sum_congr rfl fun f hf => ?_
              have hl := (mem_filter.1 hf).2.length_le
              simp only [List.length_cons] at hl ⊢
              rw [show f.length - b.length = (f.length - (b.length + 1)) + 1 by omega, pow_succ,
                mul_inv, mul_comm]
          _ = (d : ℝ)⁻¹ * ∑ f ∈ Fu, (((d : ℝ) ^ (f.length - (u :: b).length))⁻¹) := by
              rw [mul_sum]
          _ ≤ (d : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (d : ℝ)⁻¹ := mul_one _
      calc ∑ u ∈ nxt F b, ∑ f ∈ F.filter (fun f => (u :: b) <:+ f),
            (((d : ℝ) ^ (f.length - b.length))⁻¹)
          ≤ ∑ _u ∈ nxt F b, (d : ℝ)⁻¹ := sum_le_sum hu
        _ = (nxt F b).card * (d : ℝ)⁻¹ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ d * (d : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hbr b (List.suffix_refl b)) (by positivity)
        _ = 1 := mul_inv_cancel₀ hdR.ne'

/-! ### The window hazard: recursion and telescoping -/

variable {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}

lemma ext_one (b : List V) : ext H 1 b = step H b := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, ext_succ, ext_zero, singleton_biUnion]

lemma slots_two {l : List V} (hl : 2 ≤ l.length) : slots d l = d := by
  simp only [slots, if_neg (by omega : ¬ l.length ≤ 1)]

/-- **One-step recursion of the window hazard** at a directed state. -/
theorem hz_succ (hd : 1 ≤ d) {b : List V} (hb2 : 2 ≤ b.length) (W : ℕ) :
    hz H d b (W + 1) = 1 - ((step H b).card : ℝ) / d +
      (d : ℝ)⁻¹ * ∑ b' ∈ step H b, hz H d b' W := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold hz
  rw [show W + 1 = 1 + W by omega, ext_add, ext_one, sum_biUnion (ext_pairwiseDisjoint _ _)]
  have h1 : ∀ b' ∈ step H b, ∑ l ∈ ext H W b', runW d b l =
      (d : ℝ)⁻¹ * ∑ l ∈ ext H W b', runW d b' l := by
    intro b' hb'
    have hb'1 : b' ∈ ext H 1 b := by rw [ext_one]; exact hb'
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [runW_trans hb'1 hl, runW_child hb', slots_two hb2]
  rw [sum_congr rfl h1]
  have h3 : ∑ b' ∈ step H b, (1 - ∑ l ∈ ext H W b', runW d b' l) =
      ((step H b).card : ℝ) - ∑ b' ∈ step H b, ∑ l ∈ ext H W b', runW d b' l := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  rw [h3, ← mul_sum, div_eq_mul_inv]
  ring

/-- The window hazard telescoped over depths. -/
theorem hz_eq_sum (hd : 1 ≤ d) {b : List V} (hb2 : 2 ≤ b.length) (W : ℕ) :
    hz H d b W = ∑ t ∈ range W, ∑ l ∈ ext H t b,
      ((d : ℝ) ^ t)⁻¹ * (1 - ((step H l).card : ℝ) / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  induction W with
  | zero => simp [hz, ext_zero, runW_self]
  | succ W ih =>
    rw [sum_range_succ, ← ih]
    unfold hz
    rw [sum_runW_succ]
    have hrw : ∀ l ∈ ext H W b, runW d b l = ((d : ℝ) ^ W)⁻¹ := fun l hl =>
      runW_eq_of_two_le hb2 hl
    have hsl : ∀ l ∈ ext H W b, slots d l = d := fun l hl =>
      slots_two (by have := length_of_mem_ext hl; omega)
    rw [sum_congr rfl fun l hl => by rw [hrw l hl, hsl l hl]]
    have : ∑ l ∈ ext H W b, runW d b l = ∑ l ∈ ext H W b, ((d : ℝ) ^ W)⁻¹ :=
      sum_congr rfl hrw
    rw [this]
    simp only [mul_sub, mul_one, sum_sub_distrib]
    ring

/-- The window hazard is nondecreasing in the window. -/
theorem hz_le_succ (hd : 1 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) {b : List V} (hb : b ∈ SP H)
    (hb2 : 2 ≤ b.length) (W : ℕ) : hz H d b W ≤ hz H d b (W + 1) := by
  rw [hz_eq_sum hd hb2, hz_eq_sum hd hb2, sum_range_succ]
  refine le_add_of_nonneg_right (sum_nonneg fun l hl => mul_nonneg (by positivity) ?_)
  have hlSP := mem_SP_of_mem_ext hb hl
  have := stopFactor_nonneg (d := d) hd hdeg hlSP
  rwa [slots_two (by have := length_of_mem_ext hl; omega)] at this

theorem hz_mono (hd : 1 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) {b : List V} (hb : b ∈ SP H)
    (hb2 : 2 ≤ b.length) {W W' : ℕ} (h : W ≤ W') : hz H d b W ≤ hz H d b W' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hz_le_succ hd hdeg hb hb2 _)

/-! ### Prefix-free families of walks containing a repeat -/

/-- Every step of the walks of `F` beyond `b` is a nonreversing step of `H`. -/
def NRw (H : SimpleGraph V) (b : List V) (F : Finset (List V)) : Prop :=
  ∀ f ∈ F, ∀ (u : V) (m : List V), b <:+ m → (u :: m) <:+ f →
    ∃ a c r, m = a :: c :: r ∧ H.Adj a u ∧ u ≠ c

lemma NRw.mono {b : List V} {F F' : Finset (List V)} (h : F ⊆ F') (hF : NRw H b F') : NRw H b F :=
  fun f hf => hF f (h hf)

lemma NRw.cons {b : List V} {F : Finset (List V)} (hF : NRw H b F) (u : V) : NRw H (u :: b) F :=
  fun f hf u' m hm hs => hF f hf u' m ((List.suffix_cons u b).trans hm) hs

/-- Branching at most `d` along nonreversing walks. -/
lemma nxt_card_le (hdeg : ∀ v, H.degree v ≤ d + 1) {b : List V} (hb : b ∈ SP H)
    (hb2 : 2 ≤ b.length) {F : Finset (List V)} (hF : NRw H b F) {m : List V} (hm : b <:+ m) :
    (nxt F m).card ≤ d := by
  rcases (nxt F m).eq_empty_or_nonempty with h0 | ⟨u₀, hu₀⟩
  · rw [h0]; simp
  obtain ⟨f₀, hf₀, hs₀⟩ := mem_nxt.1 hu₀
  -- `m = a :: c :: r` with `a ~ c`
  have hmc : ∃ a c r, m = a :: c :: r ∧ H.Adj a c := by
    by_cases hbm : b = m
    · subst hbm
      obtain ⟨-, -, hc⟩ := mem_SP.1 hb
      match b, hb2, hc with
      | a :: c :: r, _, hc => exact ⟨a, c, r, rfl, (List.isChain_cons_cons.1 hc).1⟩
    · obtain ⟨u, m', rfl⟩ : ∃ u m', m = u :: m' := by
        cases m with
        | nil => exact absurd (List.eq_nil_of_suffix_nil hm) (by intro h; subst h; simp at hb2)
        | cons u m' => exact ⟨u, m', rfl⟩
      have hbm' : b <:+ m' := by
        rcases List.suffix_cons_iff.1 hm with h | h
        · exact absurd h hbm
        · exact h
      obtain ⟨a, c, r, rfl, hac, -⟩ := hF f₀ hf₀ u m' hbm' ((List.suffix_cons u₀ _).trans hs₀)
      exact ⟨u, a, c :: r, rfl, hac.symm⟩
  obtain ⟨a, c, r, rfl, hac⟩ := hmc
  have hsub : nxt F (a :: c :: r) ⊆ (H.neighborFinset a).erase c := by
    intro u hu
    obtain ⟨f, hf, hs⟩ := mem_nxt.1 hu
    obtain ⟨a', c', r', he, ha'u, huc'⟩ := hF f hf u _ hm hs
    obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ c' = c ∧ r' = r := by
      simp only [List.cons.injEq] at he; exact ⟨he.1.symm, he.2.1.symm, he.2.2.symm⟩
    exact mem_erase.2 ⟨huc', (SimpleGraph.mem_neighborFinset _ _ _).2 ha'u⟩
  refine (card_le_card hsub).trans ?_
  rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hac),
    SimpleGraph.card_neighborFinset_eq_degree]
  have := hdeg a
  omega

/-- Pull out the first step of the extensions through `u :: b`. -/
lemma sum_filter_shift (F : Finset (List V)) (b : List V) (u : V) :
    ∑ f ∈ F.filter (fun f => (u :: b) <:+ f), (((d : ℝ) ^ (f.length - b.length))⁻¹) =
      (d : ℝ)⁻¹ * ∑ f ∈ F.filter (fun f => (u :: b) <:+ f),
        (((d : ℝ) ^ (f.length - (u :: b).length))⁻¹) := by
  rw [mul_sum]
  refine sum_congr rfl fun f hf => ?_
  have hl := (mem_filter.1 hf).2.length_le
  simp only [List.length_cons] at hl ⊢
  rw [show f.length - b.length = (f.length - (b.length + 1)) + 1 by omega, pow_succ,
    mul_inv, mul_comm]

lemma exists_two {b : List V} (hb2 : 2 ≤ b.length) : ∃ a c r, b = a :: c :: r := by
  match b, hb2 with
  | a :: c :: r, _ => exact ⟨a, c, r, rfl⟩

/-- **Prefix-free families of walks containing a repeat are charged by the window hazard**:
`Σ_{f ∈ F} d^{-(|f| - |b|)} ≤ r(b, W)`. -/
theorem pf_le_hz (hd : 1 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) :
    ∀ (W : ℕ) (b : List V), b ∈ SP H → 2 ≤ b.length → ∀ F : Finset (List V),
      (∀ f ∈ F, b <:+ f ∧ f.length ≤ b.length + W ∧ ¬ f.Nodup) → PFree F → NRw H b F →
      ∑ f ∈ F, (((d : ℝ) ^ (f.length - b.length))⁻¹) ≤ hz H d b W := by
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  intro W
  induction W with
  | zero =>
    intro b hb hb2 F hF _ _
    have hF0 : F = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro f hf
      obtain ⟨hs, hl, hnd⟩ := hF f hf
      have := hs.eq_of_length (by have := hs.length_le; omega)
      subst this
      exact hnd (mem_SP.1 hb).2.1
    rw [hF0, sum_empty]
    exact hz_nonneg hd hdeg hb 0
  | succ W ih =>
    intro b hb hb2 F hF hpf hnr
    have hbnd : b.Nodup := (mem_SP.1 hb).2.1
    have hne : ∀ f ∈ F, b <:+ f ∧ b ≠ f := fun f hf =>
      ⟨(hF f hf).1, fun h => (hF f hf).2.2 (h ▸ hbnd)⟩
    rw [sum_split_nxt hne, hz_succ hd hb2,
      ← sum_filter_add_sum_filter_not (nxt F b) (fun u => u ∈ b)]
    set rep := (nxt F b).filter (fun u => u ∈ b)
    set fr := (nxt F b).filter (fun u => u ∉ b)
    -- repeats: Kraft
    have hrep : ∀ u ∈ rep, ∑ f ∈ F.filter (fun f => (u :: b) <:+ f),
        (((d : ℝ) ^ (f.length - b.length))⁻¹) ≤ (d : ℝ)⁻¹ := by
      intro u _
      rw [sum_filter_shift]
      have hk := kraft hd0 W (u :: b) (F.filter (fun f => (u :: b) <:+ f))
        (fun f hf => by
          obtain ⟨hfF, hs⟩ := mem_filter.1 hf
          exact ⟨hs, by have := (hF f hfF).2.1; simp; omega⟩)
        (hpf.mono (filter_subset _ _))
        (fun m hm => nxt_card_le hdeg hb hb2 (hnr.mono (filter_subset _ _))
          ((List.suffix_cons u b).trans hm))
      calc (d : ℝ)⁻¹ * _ ≤ (d : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hk (by positivity)
        _ = (d : ℝ)⁻¹ := mul_one _
    -- fresh first steps: induction
    have hstep : ∀ u ∈ fr, (u :: b) ∈ step H b := by
      intro u hu
      obtain ⟨hu, hub⟩ := mem_filter.1 hu
      obtain ⟨f, hf, hs⟩ := mem_nxt.1 hu
      obtain ⟨a, c, r, rfl, hau, -⟩ := hnr f hf u b (List.suffix_refl _) hs
      exact mem_step.2 ⟨a, c :: r, u, rfl, hau, hub, rfl⟩
    have hfr : ∀ u ∈ fr, ∑ f ∈ F.filter (fun f => (u :: b) <:+ f),
        (((d : ℝ) ^ (f.length - b.length))⁻¹) ≤ (d : ℝ)⁻¹ * hz H d (u :: b) W := by
      intro u hu
      rw [sum_filter_shift]
      have hub : (u :: b) ∈ SP H := by
        have h1 : (u :: b) ∈ ext H 1 b := by rw [ext_one]; exact hstep u hu
        exact mem_SP_of_mem_ext hb h1
      have hI := ih (u :: b) hub (by simp; omega) (F.filter (fun f => (u :: b) <:+ f))
        (fun f hf => by
          obtain ⟨hfF, hs⟩ := mem_filter.1 hf
          exact ⟨hs, by have := (hF f hfF).2.1; simp; omega, (hF f hfF).2.2⟩)
        (hpf.mono (filter_subset _ _)) ((hnr.mono (filter_subset _ _)).cons u)
      exact mul_le_mul_of_nonneg_left hI (by positivity)
    -- counting the first steps
    obtain ⟨a, c, r, hbe⟩ := exists_two hb2
    have hac : H.Adj a c := by
      have hc := (mem_SP.1 hb).2.2
      rw [hbe] at hc
      exact (List.isChain_cons_cons.1 hc).1
    have hrep_sub : rep ⊆ (H.neighborFinset a).erase c := by
      intro u hu
      obtain ⟨f, hf, hs⟩ := mem_nxt.1 (mem_filter.1 hu).1
      obtain ⟨a', c', r', he, hau, huc⟩ := hnr f hf u b (List.suffix_refl _) hs
      rw [hbe] at he
      simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl, -⟩ := he
      exact mem_erase.2 ⟨huc, (SimpleGraph.mem_neighborFinset _ _ _).2 hau⟩
    have hfresh_sub : (H.neighborFinset a).filter (fun w => w ∉ b) ⊆ (H.neighborFinset a).erase c :=
      fun w hw => by
        obtain ⟨hw, hwb⟩ := mem_filter.1 hw
        refine mem_erase.2 ⟨fun h => hwb ?_, hw⟩
        rw [hbe, h]; simp
    have hdisj : Disjoint rep ((H.neighborFinset a).filter (fun w => w ∉ b)) := by
      rw [disjoint_left]
      intro u hu hu'
      exact (mem_filter.1 hu').2 (mem_filter.1 hu).2
    have hstep_card : (step H b).card ≤ ((H.neighborFinset a).filter (fun w => w ∉ b)).card := by
      rw [hbe]
      exact card_image_le
    have hcount : rep.card + (step H b).card ≤ d := by
      have h1 := card_le_card (union_subset hrep_sub hfresh_sub)
      rw [card_union_of_disjoint hdisj, card_erase_of_mem
        ((SimpleGraph.mem_neighborFinset _ _ _).2 hac), SimpleGraph.card_neighborFinset_eq_degree]
        at h1
      have := hdeg a
      omega
    -- fresh sum ≤ sum over all of `step b`
    have hsum_fr : ∑ u ∈ fr, hz H d (u :: b) W ≤ ∑ b' ∈ step H b, hz H d b' W := by
      rw [← sum_image (f := fun b' => hz H d b' W) (g := fun u => u :: b)
        (fun _ _ _ _ h => (List.cons.inj h).1)]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun b' hb' _ => ?_
      · intro b' hb'
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hb'
        exact hstep u hu
      · have h1 : b' ∈ ext H 1 b := by rw [ext_one]; exact hb'
        exact hz_nonneg hd hdeg (mem_SP_of_mem_ext hb h1) W
    calc ∑ u ∈ rep, ∑ f ∈ F.filter (fun f => (u :: b) <:+ f), (((d : ℝ) ^ (f.length - b.length))⁻¹)
          + ∑ u ∈ fr, ∑ f ∈ F.filter (fun f => (u :: b) <:+ f),
            (((d : ℝ) ^ (f.length - b.length))⁻¹)
        ≤ ∑ _u ∈ rep, (d : ℝ)⁻¹ + ∑ u ∈ fr, (d : ℝ)⁻¹ * hz H d (u :: b) W :=
          add_le_add (sum_le_sum hrep) (sum_le_sum hfr)
      _ = rep.card * (d : ℝ)⁻¹ + (d : ℝ)⁻¹ * ∑ u ∈ fr, hz H d (u :: b) W := by
          rw [sum_const, nsmul_eq_mul, mul_sum]
      _ ≤ ((d : ℝ) - (step H b).card) * (d : ℝ)⁻¹ +
            (d : ℝ)⁻¹ * ∑ b' ∈ step H b, hz H d b' W := by
          gcongr
          have : ((rep.card + (step H b).card : ℕ) : ℝ) ≤ d := by exact_mod_cast hcount
          push_cast at this
          linarith
      _ = 1 - ((step H b).card : ℝ) / d + (d : ℝ)⁻¹ * ∑ b' ∈ step H b, hz H d b' W := by
          field_simp

end CriticalCounting.Walks.Prop31.Away
