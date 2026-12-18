import CriticalCounting.Walks.Prop31.Geom.Hazard

/-!
# Walks paper, Lemma 5.2, (eq:hazard) for the reversed word

Paper (§5, proof of Lemma 5.2): "The estimate holds also for the reversed word by symmetry of
`d^{-|π|}` and summing over possible reverse starts."

## Objects

For the final word `l` of the walk from `q`, with positions `word q l = [X_0, …, X_t]` (head
first, read as a state it is the raw walk started loose at `X_t` that has walked back to `X_0`),
the reversed prefix through `X_{t-j}` is `(word q l).drop (t - j)`, and
`hzRevSum G d q w l = Σ_{j ≤ t} r((word q l).drop (t - j), w)` (defined in `Hazard.lean`).

## Results

* `hazard_rev_w`: for `w ≥ 1`, `β ≥ 0`: `Pr[Σ_j r^{rev}_j(w) > w(β+1)] ≤ (d+1)/d · w n³ e^{-β}`.
* `hazard_rev`: for every `c₀ ≥ 0`, `L ≥ 2 + log(n+2)`: except on mass `e^{-c₀ L⁴}`,
  `Σ_j r^{rev}_j(w) ≤ (c₀ + 7) L⁴ w` for all `w ≥ 1`.

## Method

`stopW ≤ runW ≤ d^{-t}`; the map `l ↦ word q l` is injective into the simple paths of length `t`,
and a simple path `π` of length `t` ending at `y` (as a state of the loose walk from `y`) has
`d^{-t} ≤ (d+1)/d · runW [y] π`. Its reversed hazard sum is the forward hazard sum of the loose walk
from `y`, which only grows along extensions; so the raw mass at length `t` of bad paths is at most
the stopped probability of `hazard_w` from `[y]`. Sum over `y` and `t < n`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Geom

open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

variable (G d) in
/-- The hazard sum of a path `pp` read as a state of the loose walk from its last vertex. -/
def hzS (w : ℕ) (pp : List V) : ℝ :=
  ∑ j ∈ range pp.length, hz G d (pp.drop (pp.length - 1 - j)) w

lemma hzSum_single {y : V} {pp : List V} (hpp : pp ≠ []) (w : ℕ) :
    hzSum G d [y] w pp = hzS G d w pp := by
  have hpos := List.length_pos_of_ne_nil hpp
  unfold hzSum hzS stAt depth
  simp only [List.length_singleton]
  rw [show pp.length - 1 + 1 = pp.length by omega]

lemma length_word {q l : List V} (hq : q ∈ SP G) {t : ℕ} (hl : l ∈ ext G t q) :
    (word q l).length = depth q l + 1 := by
  have h1 := length_of_mem_ext hl
  have h3 := List.length_pos_of_ne_nil (ne_nil_of_mem_SP hq)
  unfold word depth
  rw [List.length_reverse, List.length_take]
  omega

lemma hzRevSum_eq {q l : List V} (hq : q ∈ SP G) {t : ℕ} (hl : l ∈ ext G t q) (w : ℕ) :
    hzRevSum G d q w l = hzS G d w (word q l) := by
  unfold hzRevSum hzS
  rw [length_word hq hl, Nat.add_sub_cancel]

/-- The hazard sum of a state only grows along extensions. -/
lemma hzSum_mono_ext (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q pp l : List V}
    (hq : q ∈ SP G) {t s : ℕ} (hpp : pp ∈ ext G t q) (hl : l ∈ ext G s pp) (w : ℕ) :
    hzSum G d q w pp ≤ hzSum G d q w l := by
  have hl' := ext_trans hpp hl
  unfold hzSum
  rw [depth_of_mem_ext hpp, depth_of_mem_ext hl']
  have hsub : range (t + 1) ⊆ range (t + s + 1) := range_subset_range.2 (by omega)
  calc ∑ i ∈ range (t + 1), hz G d (stAt q pp i) w
      = ∑ i ∈ range (t + 1), hz G d (stAt q l i) w := by
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.1 hi
        unfold stAt
        rw [depth_of_mem_ext hpp, depth_of_mem_ext hl',
          show t + s - i = s + (t - i) by omega, ← List.drop_drop, drop_of_mem_ext hl]
    _ ≤ ∑ i ∈ range (t + s + 1), hz G d (stAt q l i) w :=
        sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
          hz_nonneg hd hdeg (mem_SP_of_mem_ext hq
            (stAt_mem_ext hl' (by have := mem_range.1 hi; omega))) w

/-- A simple path of length `t` ending at `y`, as a state of the loose walk from `y`, has raw
weight at least `d/(d+1) · d^{-t}`. -/
lemma runW_single_ge (hd : 1 ≤ d) {y : V} {pp : List V} {t : ℕ} (hpp : pp ∈ ext G t [y]) :
    ((d : ℝ) ^ t)⁻¹ ≤ ((d : ℝ) + 1) / d * runW d [y] pp := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  induction t generalizing pp with
  | zero =>
    rw [ext_zero, mem_singleton] at hpp; subst hpp
    rw [runW_self, pow_zero, inv_one, mul_one, le_div_iff₀ hd0]; linarith
  | succ t ih =>
    rw [ext_succ, mem_biUnion] at hpp
    obtain ⟨pp', hpp', hstep⟩ := hpp
    obtain ⟨v, p, w, rfl, -, -, rfl⟩ := mem_step.1 hstep
    have hlen : ([y] : List V).length ≤ (v :: p).length := length_le_of_mem_ext hpp'
    rw [runW_cons hlen]
    have hih := ih hpp'
    cases t with
    | zero =>
      rw [ext_zero, mem_singleton] at hpp'
      rw [hpp', runW_self, slots]
      simp only [List.length_singleton, le_refl, if_true, one_mul, zero_add, pow_one]
      rw [div_mul_eq_mul_div, mul_inv_cancel₀ (by positivity : (d : ℝ) + 1 ≠ 0), one_div]
    | succ t =>
      have hl2 : ¬ (v :: p).length ≤ 1 := by
        have h := length_of_mem_ext hpp'
        simp only [List.length_cons, List.length_nil] at h ⊢
        omega
      rw [slots, if_neg hl2, pow_succ, mul_inv]
      calc ((d : ℝ) ^ (t + 1))⁻¹ * (d : ℝ)⁻¹
          ≤ (((d : ℝ) + 1) / d * runW d [y] (v :: p)) * (d : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hih (by positivity)
        _ = _ := by ring

/-- The reversal of a simple path is a simple path. -/
lemma word_mem_ext {x : V} {p l : List V} (hq : x :: p ∈ SP G) {t : ℕ}
    (hl : l ∈ ext G t (x :: p)) : ∃ y, word (x :: p) l ∈ ext G t [y] := by
  have h := (ScoreStopped.stem_of_ext hq hl).1
  rw [mem_spaths] at h
  obtain ⟨hlen, -, hnd, hc⟩ := h
  set pp := word (x :: p) l
  have hne : pp ≠ [] := by
    intro h0; rw [h0] at hlen; simp at hlen
  refine ⟨pp.getLast hne, ?_⟩
  show pp ∈ spaths G t (pp.getLast hne)
  rw [mem_spaths]
  refine ⟨by simpa using hlen, ?_, List.nodup_reverse.1 hnd, ?_⟩
  · rw [List.singleton_suffix_iff_getLast?_eq_some, List.getLast?_eq_some_getLast hne]
  · have := List.isChain_reverse.1 hc
    exact this.imp fun a b h => h.symm

lemma ext_single_disjoint (t : ℕ) :
    ((univ : Finset V) : Set V).PairwiseDisjoint (fun y => ext G t [y]) := by
  intro y _ y' _ hyy'
  rw [Function.onFun, Finset.disjoint_left]
  intro pp h1 h2
  have g1 := ((mem_ext (List.cons_ne_nil y []) (List.nodup_singleton y)
    (List.isChain_singleton y)).1 h1).2.1
  have g2 := ((mem_ext (List.cons_ne_nil y' []) (List.nodup_singleton y')
    (List.isChain_singleton y')).1 h2).2.1
  rw [List.singleton_suffix_iff_getLast?_eq_some] at g1 g2
  rw [g1] at g2
  exact hyy' (Option.some.inj g2)

/-- Per length: the weight `d^{-t}` of the forward paths whose word is `bad` is paid by the raw
masses at length `t` of the loose walks from the possible reverse starts. -/
lemma rev_len_le (hd : 1 ≤ d) {x : V} {p : List V} (hq : x :: p ∈ SP G) (t : ℕ)
    (bad : List V → Prop) [DecidablePred bad] :
    ∑ l ∈ ext G t (x :: p), (if bad (word (x :: p) l) then ((d : ℝ) ^ t)⁻¹ else 0) ≤
      ((d : ℝ) + 1) / d * ∑ y : V, rawMass G d [y] t bad := by
  calc ∑ l ∈ ext G t (x :: p), (if bad (word (x :: p) l) then ((d : ℝ) ^ t)⁻¹ else 0)
      ≤ ∑ pp ∈ (univ : Finset V).biUnion (fun y => ext G t [y]),
          (if bad pp then ((d : ℝ) ^ t)⁻¹ else 0) := by
        refine sum_le_sum_of_injOn' (fun l => word (x :: p) l) ?_ ?_ (fun _ _ => le_rfl)
          fun _ _ => by split_ifs <;> positivity
        · intro a ha b hb he
          have h1 := (ScoreStopped.stem_of_ext hq ha).2
          have h2 := (ScoreStopped.stem_of_ext hq hb).2
          simp only at he
          rw [← h1, ← h2, he]
        · intro l hl
          obtain ⟨y, hy⟩ := word_mem_ext hq hl
          exact mem_biUnion.2 ⟨y, mem_univ _, hy⟩
    _ = ∑ y : V, ∑ pp ∈ ext G t [y], (if bad pp then ((d : ℝ) ^ t)⁻¹ else 0) :=
        sum_biUnion (ext_single_disjoint t)
    _ ≤ ∑ y : V, ∑ pp ∈ ext G t [y],
          ((d : ℝ) + 1) / d * (if bad pp then runW d [y] pp else 0) := by
        refine sum_le_sum fun y _ => sum_le_sum fun pp hpp => ?_
        split_ifs
        · exact runW_single_ge hd hpp
        · simp
    _ = ((d : ℝ) + 1) / d * ∑ y : V, rawMass G d [y] t bad := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [rawMass, mul_sum]

/-- The raw mass at length `t` of the paths with a large hazard sum, as loose walks from `[y]`,
is paid by the forward hazard bound from `[y]`. -/
lemma raw_hzS_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (y : V) (t : ℕ) {w : ℕ}
    (hw : 1 ≤ w) {β : ℝ} (hβ : 0 ≤ β) :
    rawMass G d [y] t (fun pp => (w : ℝ) * (β + 1) < hzS G d w pp) ≤
      w * Fintype.card V * exp (-β) := by
  have hy : [y] ∈ SP G := mem_SP.2 ⟨List.cons_ne_nil _ _, List.nodup_singleton y,
    List.isChain_singleton y⟩
  refine (rawMass_le_runProb hd hdeg hy t _
    (fun l => (w : ℝ) * (β + 1) < hzSum G d [y] w l) ?_).trans (hazard_w hd hdeg hy hw hβ)
  intro pp hpp hb s l hl
  have hppne : pp ≠ [] := ne_nil_of_mem_ext (List.cons_ne_nil _ _) hpp
  have h1 : (w : ℝ) * (β + 1) < hzSum G d [y] w pp := by
    rw [hzSum_single hppne]; exact hb
  exact lt_of_lt_of_le h1 (hzSum_mono_ext hd hdeg hy hpp hl w)

/-- **(eq:hazard) for the reversed word, one window length, raw mass at length `t`.** -/
theorem hazard_rev_w_raw (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq : q ∈ SP G) (t : ℕ) {w : ℕ} (hw : 1 ≤ w) {β : ℝ} (hβ : 0 ≤ β) :
    rawMass G d q t (fun l => (w : ℝ) * (β + 1) < hzRevSum G d q w l) ≤
      ((d : ℝ) + 1) / d * (w * (Fintype.card V : ℝ) ^ 2 * exp (-β)) := by
  obtain ⟨x, p, rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_SP hq)
  have hdd : 0 ≤ ((d : ℝ) + 1) / d := by positivity
  calc rawMass G d (x :: p) t (fun l => (w : ℝ) * (β + 1) < hzRevSum G d (x :: p) w l)
      ≤ ∑ l ∈ ext G t (x :: p), (if (w : ℝ) * (β + 1) < hzS G d w (word (x :: p) l)
          then ((d : ℝ) ^ t)⁻¹ else 0) := by
        unfold rawMass
        refine sum_le_sum fun l hl => ?_
        beta_reduce
        rw [hzRevSum_eq hq hl]
        split_ifs
        · exact ScoreExpectation.runW_le hd hl
        · exact le_rfl
    _ ≤ ((d : ℝ) + 1) / d * ∑ y : V,
          rawMass G d [y] t (fun pp => (w : ℝ) * (β + 1) < hzS G d w pp) :=
        rev_len_le hd hq t (fun pp => (w : ℝ) * (β + 1) < hzS G d w pp)
    _ ≤ ((d : ℝ) + 1) / d * ∑ _y : V, (w * Fintype.card V * exp (-β) : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => raw_hzS_le hd hdeg y t hw hβ) hdd
    _ = ((d : ℝ) + 1) / d * (w * (Fintype.card V : ℝ) ^ 2 * exp (-β)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **(eq:hazard) for the reversed word, one window length.** -/
theorem hazard_rev_w (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq : q ∈ SP G) {w : ℕ} (hw : 1 ≤ w) {β : ℝ} (hβ : 0 ≤ β) :
    runProb G d q (fun l => (w : ℝ) * (β + 1) < hzRevSum G d q w l) ≤
      ((d : ℝ) + 1) / d * (w * (Fintype.card V : ℝ) ^ 3 * exp (-β)) := by
  set n := Fintype.card V
  have hstop : ∀ t, ∑ l ∈ ext G t q,
      (if (w : ℝ) * (β + 1) < hzRevSum G d q w l then stopW G d q l else 0) ≤
      rawMass G d q t (fun l => (w : ℝ) * (β + 1) < hzRevSum G d q w l) := by
    intro t
    unfold rawMass
    refine sum_le_sum fun l hl => ?_
    beta_reduce
    split_ifs
    · rw [stopW]
      refine mul_le_of_le_one_right (runW_nonneg hd _ _) ?_
      have := slots_pos hd l
      have : 0 ≤ ((step G l).card : ℝ) / slots d l := by positivity
      linarith
    · exact le_rfl
  unfold runProb
  calc ∑ t ∈ range n, ∑ l ∈ ext G t q,
        (if (w : ℝ) * (β + 1) < hzRevSum G d q w l then stopW G d q l else 0)
      ≤ ∑ _t ∈ range n, ((d : ℝ) + 1) / d * (w * (n : ℝ) ^ 2 * exp (-β)) :=
        sum_le_sum fun t _ => (hstop t).trans (hazard_rev_w_raw hd hdeg hq t hw hβ)
    _ = ((d : ℝ) + 1) / d * (w * (n : ℝ) ^ 3 * exp (-β)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The trivial bound for the reversed sum. -/
lemma hzRevSum_le_card (hd : 1 ≤ d) {q l : List V} (hq : q ∈ SP G) {t : ℕ}
    (hl : l ∈ ext G t q) (w : ℕ) : hzRevSum G d q w l ≤ Fintype.card V := by
  unfold hzRevSum
  calc ∑ j ∈ range (depth q l + 1), hz G d ((word q l).drop (depth q l - j)) w
      ≤ ∑ _j ∈ range (depth q l + 1), (1 : ℝ) := sum_le_sum fun j _ => hz_le_one hd _ _
    _ = ((depth q l + 1 : ℕ) : ℝ) := by simp
    _ ≤ Fintype.card V := by exact_mod_cast (depth_lt_card hq hl)

/-- **(eq:hazard) for the reversed word**: for every `c₀ ≥ 0` and `L ≥ 2 + log(n+2)`, from every
simple start, except on mass `e^{-c₀L⁴}`: `Σ_j r^{rev}_j(w) ≤ (c₀ + 7) L⁴ w` for all `w ≥ 1`. -/
theorem hazard_rev (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq : q ∈ SP G) {L c₀ : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) :
    runProb G d q (fun l => ∃ w : ℕ, 1 ≤ w ∧ (c₀ + 7) * L ^ 4 * w < hzRevSum G d q w l) ≤
      exp (-(c₀ * L ^ 4)) := by
  have hL2 := two_le_L hL
  set n := Fintype.card V
  set β := c₀ * L ^ 4 + 6 * L with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdd : ((d : ℝ) + 1) / d ≤ 2 := by
    rw [div_le_iff₀ hd0]; have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcover := runProb_finset_union hd hdeg hq (Ico 1 n)
    (fun w l => (w : ℝ) * (β + 1) < hzRevSum G d q w l)
    (fun l => ∃ w : ℕ, 1 ≤ w ∧ (c₀ + 7) * L ^ 4 * w < hzRevSum G d q w l) ?_
  · refine hcover.trans ?_
    calc ∑ w ∈ Ico 1 n, runProb G d q (fun l => (w : ℝ) * (β + 1) < hzRevSum G d q w l)
        ≤ ∑ w ∈ Ico 1 n, ((d : ℝ) + 1) / d * (w * (n : ℝ) ^ 3 * exp (-β)) :=
          sum_le_sum fun w hw => hazard_rev_w hd hdeg hq (mem_Ico.1 hw).1 hβ0
      _ ≤ ∑ _w ∈ Ico 1 n, 2 * ((n : ℝ) * (n : ℝ) ^ 3 * exp (-β)) := by
          refine sum_le_sum fun w hw => ?_
          have : (w : ℝ) ≤ n := by exact_mod_cast (mem_Ico.1 hw).2.le
          gcongr
      _ ≤ (n : ℝ) * (2 * ((n : ℝ) * (n : ℝ) ^ 3 * exp (-β))) := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (show (Ico 1 n).card ≤ n by simp)
      _ = exp (-(c₀ * L ^ 4)) * (2 * exp (-L) * ((n : ℝ) ^ 5 * exp (-((5 : ℕ) * L)))) := by
          rw [hβ, show -(c₀ * L ^ 4 + 6 * L) = -(c₀ * L ^ 4) + (-L + -((5 : ℕ) * L)) by
            push_cast; ring, exp_add, exp_add]
          ring
      _ ≤ exp (-(c₀ * L ^ 4)) * (1 * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (pow_mul_exp_le hL 5) (by positivity)
            (by norm_num)) (exp_pos _).le
          have : 2 ≤ exp L := by linarith [add_one_le_exp L]
          rw [exp_neg, mul_inv_le_iff₀ (exp_pos L)]; linarith
      _ = _ := by ring
  · intro t l hl ⟨w, hw, hbig⟩
    have hle := hzRevSum_le_card hd hq hl w
    have hL4 : (1 : ℝ) ≤ (c₀ + 7) * L ^ 4 := by
      have : (16 : ℝ) ≤ L ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
      nlinarith
    have hwn : w < n := by
      have : (w : ℝ) < n := by
        have hw' : (w : ℝ) ≤ (c₀ + 7) * L ^ 4 * w :=
          le_mul_of_one_le_left (Nat.cast_nonneg w) hL4
        linarith
      exact_mod_cast this
    refine ⟨w, mem_Ico.2 ⟨hw, hwn⟩, ?_⟩
    have h1 := thr_le (c₀ := c₀) hL2 (by norm_num : (0 : ℝ) ≤ 6) w
    rw [show c₀ + 6 + 1 = c₀ + 7 by ring] at h1
    show (w : ℝ) * (β + 1) < hzRevSum G d q w l
    rw [hβ]
    exact lt_of_le_of_lt h1 hbig

end CriticalCounting.Walks.Prop31.Geom
