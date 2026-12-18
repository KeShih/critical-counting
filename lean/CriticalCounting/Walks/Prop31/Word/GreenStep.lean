import CriticalCounting.Walks.Prop31.Word.Defs

/-!
# Walks Prop 3.1, lane L13: one step of the path matrix of an induced graph

The first-step decomposition of the path matrix `G_W(y, v) = Σ_{π : y → v simple in W} d^{−|π|}`
(paper O1/eq:green): for `y ∈ W`,
`G_W(y, v) ≥ 𝟙[y = v] + Σ_{z ∼ y} d^{−1} G_{W ∖ y}(z, v)` (a simple path from `y` is `y`, or a first
step to a neighbour `z` followed by a simple path from `z` avoiding `y`).

This is the potential inequality behind (eq:short) (B4.2.12) and the visit counts (B4.2.8): along
the raw continuation the quantity `G_{V_s}(y_s, v)` is a supermartingale before its stop, and
`Σ_{z ∈ A} G_{W_t}(a_t, z)` dominates the expected number of future visits to `A`.

## Main statement
* `green_step`: `𝟙[y = v] + Σ_{z ∈ N(y)} d^{−1} G_{W∖y}(z, v) ≤ G_W(y, v)` for `y ∈ W`, `v ∈ W`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

lemma chain_onSet_mem {W : Finset V} : ∀ (l : List V) (a : V),
    (a :: l).IsChain (Geom.onSet G W).Adj → l ≠ [] → ∀ x ∈ a :: l, x ∈ W
  | [], _, _, h, _, _ => absurd rfl h
  | b :: l, a, h, _, x, hx => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1.2.1
    · cases l with
      | nil =>
        rw [List.mem_singleton] at hx; subst hx; exact h.1.2.2
      | cons c l => exact chain_onSet_mem (c :: l) b h.2 (List.cons_ne_nil _ _) x hx

lemma getLast?_of_suffix {p : List V} {z : V} (h : [z] <:+ p) : p.getLast? = some z := by
  obtain ⟨l, rfl⟩ := h; simp

lemma greenJ_eq_card (G' : SimpleGraph V) [DecidableRel G'.Adj] (j : ℕ) (x y : V) :
    greenJ G' d j x y = ((spaths G' j x).filter (fun p => p.head? = some y)).card * ((d : ℝ) ^ j)⁻¹ := by
  unfold greenJ
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- One step at fixed length: `Σ_{z ∈ N(y)} G^{W∖y}_j(z, v) ≤ d · G^W_{j+1}(y, v)` (as counts). -/
lemma card_step_le (W : Finset V) {y v : V} (hy : y ∈ W) (hv : v ∈ W) (hyv : y ≠ v) (j : ℕ) :
    ∑ z ∈ G.neighborFinset y,
      ((spaths (Geom.onSet G (W.erase y)) j z).filter (fun p => p.head? = some v)).card ≤
    ((spaths (Geom.onSet G W) (j + 1) y).filter (fun p => p.head? = some v)).card := by
  classical
  set A : V → Finset (List V) := fun z =>
    (spaths (Geom.onSet G (W.erase y)) j z).filter (fun p => p.head? = some v)
  have hdisj : (↑(G.neighborFinset y) : Set V).PairwiseDisjoint A := by
    intro z _ z' _ hzz
    simp only [Function.onFun]
    rw [disjoint_left]
    intro p hp hp'
    have h1 := (mem_spaths.1 (mem_filter.1 hp).1).2.1
    have h2 := (mem_spaths.1 (mem_filter.1 hp').1).2.1
    apply hzz
    exact Option.some_injective _ ((getLast?_of_suffix h1).symm.trans (getLast?_of_suffix h2))
  rw [← card_biUnion hdisj]
  refine card_le_card_of_injOn (fun p => p ++ [y]) (fun p hp => ?_)
    (fun p _ q _ h => List.append_cancel_right h)
  obtain ⟨z, hz, hp⟩ := mem_biUnion.1 hp
  obtain ⟨hps, hhead⟩ := mem_filter.1 hp
  obtain ⟨hlen, hsuf, hnd, hch⟩ := mem_spaths.1 hps
  have hzy : G.Adj y z := (SimpleGraph.mem_neighborFinset _ _ _).1 hz
  -- all vertices of `p` lie in `W ∖ y`
  have hmem : ∀ x ∈ p, x ∈ W.erase y := by
    rcases p with _ | ⟨a, l⟩
    · simp at hlen
    · rcases l with _ | ⟨b, l⟩
      · intro x hx
        rw [List.mem_singleton] at hx
        rw [hx]
        have : a = v := by simpa using hhead
        rw [this]
        exact mem_erase.2 ⟨Ne.symm hyv, hv⟩
      · exact chain_onSet_mem (b :: l) a hch (List.cons_ne_nil _ _)
  have hlast : p.getLast? = some z := getLast?_of_suffix hsuf
  refine mem_filter.2 ⟨mem_spaths.2 ⟨by simp [hlen], List.suffix_append _ _, ?_, ?_⟩, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton y, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    rw [hb] at hab
    rw [hab] at ha
    exact (mem_erase.1 (hmem y ha)).1 rfl
  · rw [List.isChain_append]
    refine ⟨hch.imp fun a b h => ⟨h.1, (mem_erase.1 h.2.1).2, (mem_erase.1 h.2.2).2⟩,
      List.isChain_singleton y, ?_⟩
    intro a ha b hb
    have ha' : a = z := by rw [hlast] at ha; simpa [eq_comm] using ha
    have hb' : b = y := by simpa [eq_comm] using hb
    rw [ha', hb']
    have hzW := (mem_erase.1 (hmem z (List.mem_of_getLast? hlast))).2
    exact ⟨hzy.symm, hzW, hy⟩
  · rcases p with _ | ⟨a, l⟩
    · simp at hlen
    · simpa using hhead

/-- **First-step inequality** for the path matrix of an induced graph. -/
theorem green_step (hd : 0 < d) (W : Finset V) {y v : V} (hy : y ∈ W) (hv : v ∈ W) :
    (if y = v then (1 : ℝ) else 0) +
      ∑ z ∈ G.neighborFinset y, (d : ℝ)⁻¹ * green (Geom.onSet G (W.erase y)) d z v ≤
    green (Geom.onSet G W) d y v := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨y⟩
  set n := Fintype.card V
  by_cases hyv : y = v
  · subst hyv
    rw [if_pos rfl]
    -- the step sum vanishes: no simple path in `W ∖ y` reaches `y`
    have h0 : ∀ z ∈ G.neighborFinset y, green (Geom.onSet G (W.erase y)) d z y = 0 := by
      intro z hz
      refine sum_eq_zero fun j _ => ?_
      rw [greenJ_eq_card]
      have : (spaths (Geom.onSet G (W.erase y)) j z).filter (fun p => p.head? = some y) = ∅ := by
        refine filter_eq_empty_iff.2 fun p hp hhead => ?_
        obtain ⟨hlen, hsuf, -, hch⟩ := mem_spaths.1 hp
        rcases p with _ | ⟨a, l⟩
        · simp at hlen
        · have ha : a = y := by simpa using hhead
          subst ha
          rcases l with _ | ⟨b, l⟩
          · have := getLast?_of_suffix hsuf
            simp at this
            exact (SimpleGraph.mem_neighborFinset _ _ _).1 hz |>.ne this
          · exact (mem_erase.1 (chain_onSet_mem (b :: l) a hch (List.cons_ne_nil _ _) a
              (List.mem_cons_self))).1 rfl
      rw [this, card_empty, Nat.cast_zero, zero_mul]
    rw [sum_eq_zero fun z hz => by rw [h0 z hz, mul_zero], add_zero]
    calc (1 : ℝ) = greenJ (Geom.onSet G W) d 0 y y := by
          rw [greenJ_eq_card]
          have : (spaths (Geom.onSet G W) 0 y).filter (fun p => p.head? = some y) = {[y]} := by
            ext p
            simp only [spaths, ext_zero, mem_filter, mem_singleton]
            constructor
            · exact fun h => h.1
            · intro h; subst h; exact ⟨rfl, rfl⟩
          rw [this]; simp
      _ ≤ green (Geom.onSet G W) d y y :=
          single_le_sum (f := fun j => greenJ (Geom.onSet G W) d j y y)
            (fun j _ => greenJ_nonneg _ _ _) (mem_range.2 hn)
  · rw [if_neg hyv, zero_add]
    -- sum over lengths
    have hj : ∀ j, ∑ z ∈ G.neighborFinset y, (d : ℝ)⁻¹ *
        greenJ (Geom.onSet G (W.erase y)) d j z v ≤ greenJ (Geom.onSet G W) d (j + 1) y v := by
      intro j
      simp only [greenJ_eq_card]
      have h := card_step_le (G := G) W hy hv hyv j
      have h' : (∑ z ∈ G.neighborFinset y, ((((spaths (Geom.onSet G (W.erase y)) j z).filter
          (fun p => p.head? = some v)).card : ℕ) : ℝ)) ≤
          ((((spaths (Geom.onSet G W) (j + 1) y).filter (fun p => p.head? = some v)).card : ℕ) : ℝ) := by
        exact_mod_cast h
      calc ∑ z ∈ G.neighborFinset y, (d : ℝ)⁻¹ *
            ((((spaths (Geom.onSet G (W.erase y)) j z).filter (fun p => p.head? = some v)).card : ℕ) * ((d : ℝ) ^ j)⁻¹)
          = (∑ z ∈ G.neighborFinset y, ((((spaths (Geom.onSet G (W.erase y)) j z).filter
              (fun p => p.head? = some v)).card : ℕ) : ℝ)) * ((d : ℝ) ^ (j + 1))⁻¹ := by
            rw [sum_mul]; refine sum_congr rfl fun z _ => ?_; rw [pow_succ, mul_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h' (by positivity)
    calc ∑ z ∈ G.neighborFinset y, (d : ℝ)⁻¹ * green (Geom.onSet G (W.erase y)) d z v
        = ∑ j ∈ range n, ∑ z ∈ G.neighborFinset y, (d : ℝ)⁻¹ *
            greenJ (Geom.onSet G (W.erase y)) d j z v := by
          unfold green; simp only [mul_sum]; exact sum_comm
      _ ≤ ∑ j ∈ range n, greenJ (Geom.onSet G W) d (j + 1) y v := sum_le_sum fun j _ => hj j
      _ ≤ green (Geom.onSet G W) d y v := by
          have e1 := sum_range_succ' (fun j => greenJ (Geom.onSet G W) d j y v) n
          have e2 := sum_range_succ (fun j => greenJ (Geom.onSet G W) d j y v) n
          rw [greenJ_eq_zero_of_card_le le_rfl] at e2
          have := greenJ_nonneg (G := Geom.onSet G W) (d := d) 0 y v
          unfold green
          linarith

end CriticalCounting.Walks.Prop31.Word
