import CriticalCounting.HardCore.Forecast.RejectedTags
import CriticalCounting.HardCore.Forecast.FixedTilt

/-!
# Paying the original-law high-score term of the joint ticket test

For any score w≥0 satisfying the raw clock condition, every real
departure costs at most w(N[pivot]). A passing word may emit the same
site repeatedly. Its set charge is bounded by its own departure costs,
and the time partition counts each departure once. The fixed-horizon
tilt gives two times an exponential tail, with no horizon, cell, or
inverse conditioning factor.

Integration notes (review). Status: sound, read-only review; it closes RejectedTags' nominalHigh item up to a one-line substitution. nominalHigh_le bounds the actual RejectedTags.nominalHigh = Pr_nominal(liveS ∧ total cell score > a) by 2e^{−τa}. It holds for every Good root, every t, every level r and every a. It needs PortInj, 2 ≤ d, w ≥ 0, τ ≥ 0 and the uniform Green clock hR: 4τ·Σ_y G(x,y)·charge_w(N[y]) ≤ 1 for all x. The proof has three steps. Deterministic: cell_total_le_price gives cell total ≤ Σ_{i<t} charge_w(emits_i), with no liveness needed, and emission_price gives emits ⊆ N[pivot]. live_fuel compares live nominal paths with the physical slot tree through histStep_nomMove. Then pexp_nomDecode_eq_words is used at horizon t, hR is converted to FixedTilt's raw hr by raw_collect, and FixedTilt.fuel_bound is applied. There is no sum over prefix lengths and no cell or conditioning factor. hR is exactly the conclusion of SlotCapacity.clock_of_score. With w = Bsc_k/M_w, 2^k ≥ 8·log(2n) and τ = M_w/(4·clockC(d)·log(2n)^4), this gives nominalHigh ≤ 2·exp(−a·M_w/(4·clockC·log(2n)^4)) unconditionally. That composition is not written in Lean. discard_ticket_paid gives discard(retainTicket E) ≤ discard(E) + 2e^{−τa} + e^{−b} in BranchMixed's discard units. Allocation (iii) charges 8M²·disc_r over ≲ log n levels, where M is the readout bound, not M_w. So the low-joint-event discard meets the budget once a·M_w ≳ 4·clockC·log(2n)^4·(2L + 2·log M + log log n + O(1)) and b ≳ 2L + log(M²·levels), which is polylogarithmic. Notation: this a is the total-score threshold, not Order.a of BranchMixed. Still open: discard(E) itself (the endpoint-transition glue from small_kernel, the low-pass discard, the single-word screens, the anchor budget) and their sum into disc_r; the Certificate fields word/fixed/last; one global (w, a, b, k) whose large a is also paid in green_of_score (greenC·(L' + M_w·a)·L') and whose b is paid in the e^{b} density; Mixed, Allocation, ForecastTheorem, (U14). No cost model. Duplication: the hr derivation repeats the SlotGeometry pattern (raw_collect, with dead slots via collect_dead) rather than reusing raw_collect_uniform. The RejectedTags and FixedTilt notes that call nominalHigh 'NOT bounded' or 'still unbounded', and FixedTilt's 'not instantiated on the nominal law', are superseded by this module.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-nominal-payment (sha256 fa681075...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse
open Finset RawRowTrial ForecastLayers ForecastLayers.Dyadic
open HardCore.Walk (green)
open Chronology Branch Branch.Physical Seeds PortNumbering
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)
  (w : V → ℝ)

def pivotCost (u : V) : ℝ := Scored.charge w (insert u (G.neighborFinset u))

def price (t : ℕ) (p : ℕ → NState V d) : ℝ :=
  ∑ i : Fin t, Scored.charge w (turns P p i.val).emits

private lemma emission_price (hw : ∀ y, 0 ≤ w y) (s : HState V d)
    (q : NState V d) :
    Scored.charge w (emission P (rootDart s) q) ≤ pivotCost (G := G) w s.x := by
  unfold pivotCost
  refine Scored.charge_mono hw ?_
  cases q with
  | none => simp [emission, rootDart]
  | some q =>
    obtain ⟨u,b⟩ := q
    let st : HState V d := ⟨∅,s.x,s.inc⟩
    cases ho : P.slotOf st u with
    | none => simp [emission, rootDart, show P.slotOf ⟨∅,s.x,s.inc⟩ u = none from ho]
    | some k =>
      have he : emission P (rootDart s) (some (u,b)) =
          insert s.x (((P.slots st).take k).filterMap id).toFinset := by
        simp [emission, rootDart, show P.slotOf ⟨∅,s.x,s.inc⟩ u = some k from ho, st]
      rw [he]
      refine insert_subset_insert _ ?_
      intro z hz
      obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hz)
      have hm : z ∈ ((P.slots st).filterMap id).toFinset :=
        List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨a,List.mem_of_mem_take ha,he⟩)
      obtain ⟨i,hi⟩ := (P.mem_slots_somes st z).mp hm
      rw [G.mem_neighborFinset]
      exact (P.adj_iff _ _).mpr ⟨s.inc.succAbove i,hi⟩

omit [DecidableRel G.Adj] in
/-- Every actual departure belongs to just one nominal cell. No
joint legality or support assumption is needed for this upper bound. -/
theorem cell_total_le_price (hw : ∀ y, 0 ≤ w y) (s : HState V d) (t : ℕ)
    (r : Fin (padExp t)) (σ : P.Sd s t) :
    ProductChord.total (Scored.cellScore P s t r (tag (positions r) σ) w)
      (groups (positions r) σ) ≤ price P w t (P.Xs s t σ) := by
  let c := tag (positions r) σ
  let x := groups (positions r) σ
  let τ := rep P s t r c
  have hrow (i : Fin t) :
      wordRow P s t r τ (wordAt t r i) (x (wordAt t r i)) i.val =
        turns P (P.Xs s t σ) i.val := by
    have hr := wordRow_agrees P s t r τ x i
    have hd : draw P s t r τ x = σ := draw_rep P s t r σ
    rw [hd] at hr
    exact hr
  unfold ProductChord.total price
  rw [← sum_fiberwise univ (wordAt t r)]
  refine sum_le_sum fun j _ => ?_
  refine (Scored.charge_biUnion hw (univ.filter fun i : Fin t => wordAt t r i = j)
    (fun i => (wordRow P s t r τ j (x j) i.val).emits)).trans ?_
  refine sum_le_sum fun i hi => ?_
  have ho : wordAt t r i = j := (mem_filter.mp hi).2
  rw [← ho, hrow]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma histOf_tail (s : HState V d) (p : ℕ → NState V d) (t : ℕ) :
    P.histOf s p (t+1) =
      (P.histStep s (p 1)).bind fun a => P.histOf a (fun i => p (i+1)) t := by
  induction t with
  | zero => simp [histOf]
  | succ n ih =>
    rw [histOf, ih]
    cases P.histStep s (p 1) <;> rfl

omit [Fintype V] [DecidableRel G.Adj] in
private lemma price_ext (t : ℕ) (p : ℕ → NState V d) :
    price P w t (extPath fun i : Fin (t+1) => p i) = price P w t p := by
  refine sum_congr rfl fun i _ => ?_
  simp [turns, extPath]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma price_succ (n : ℕ) (p : ℕ → NState V d) :
    price P w (n+1) p = Scored.charge w (emission P (p 0) (p 1)) +
      price P w n (fun i => p (i+1)) := by
  unfold price
  rw [Fin.sum_univ_succ]
  rfl

private lemma live_fuel (hinj : P.PortInj) (hw : ∀ y, 0 ≤ w y) {τ : ℝ} (hτ : 0 ≤ τ)
    (n : ℕ) (s : HState V d) (hs : P.Good s)
    (p : ℕ → NState V d) (u : Fin n → Fin d)
    (hp : p 0 = rootDart s) (hm : ∀ i : Fin n, P.nomMove (p i.val) (u i) = p (i.val+1))
    (hl : (P.histOf s p n).isSome = true) :
    Real.exp (τ * price P w n p) ≤ fuel (step P) (collect P (pivotCost (G := G) w)) τ n
      (start P s hs) u := by
  induction n generalizing s p with
  | zero => simp [price, fuel]
  | succ n ih =>
    have hchild : P.histStep s (p 1) = P.child s (u 0) := by
      have he : P.nomMove (p 0) (u 0) = p 1 := hm 0
      rw [← he, hp]
      exact P.histStep_nomMove hinj _ _
    rw [histOf_tail, hchild] at hl
    cases hc : P.child s (u 0) with
    | none => simp [hc] at hl
    | some a =>
      rw [hc, Option.bind_some] at hl
      have h1 : p 1 = rootDart a := by
        exact P.histOf_dart s hp 1 (fun i hi =>
          ⟨u ⟨i, by omega⟩, hm ⟨i, by omega⟩⟩) (st := a) (hchild.trans hc)
      have he : step P (start P s hs) (u 0) = start P a (P.child_good hc) :=
        Subtype.ext hc
      have hi := ih a (P.child_good hc) (fun i => p (i+1)) (Fin.tail u) h1
        (fun i => hm i.succ) hl
      rw [price_succ, hp, mul_add, Real.exp_add, fuel, he]
      exact mul_le_mul (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (emission_price P w hw s (p 1)) hτ))
        hi (Real.exp_pos _).le (Real.exp_pos _).le


private def expensive (s : HState V d) (t : ℕ) (a : ℝ) (p : ℕ → NState V d) : ℝ :=
  if (P.histOf s p t).isSome = true ∧ a < price P w t p then 1 else 0

private lemma expensive_ext (s : HState V d) (t : ℕ) (a : ℝ) (p : ℕ → NState V d) :
    expensive P w s t a (extPath fun i : Fin (t+1) => p i) = expensive P w s t a p := by
  unfold expensive
  rw [price_ext, P.histOf_congr s (p := extPath fun i : Fin (t+1) => p i) (p' := p) t
    fun i hi => by simp [extPath, min_eq_left hi]]

private lemma expensive_le (s : HState V d) (hs : P.Good s) (hinj : P.PortInj)
    (hw : ∀ y, 0 ≤ w y) {τ : ℝ} (hτ : 0 ≤ τ) (t : ℕ) (a : ℝ) (u : Fin t → Fin d) :
    expensive P w s t a (P.nomPathRec (rootDart s) u) ≤ Real.exp (-(τ * a)) *
      fuel (step P) (collect P (pivotCost (G := G) w)) τ t (start P s hs) u := by
  unfold expensive
  split
  · rename_i h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (live_fuel P w hinj hw hτ t s hs
      (P.nomPathRec (rootDart s) u) u (P.nomPathRec_zero _ _)
      (fun i => (P.nomPathRec_succ _ _ i.isLt).symm) h.1) (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left h.2.le hτ]
  · exact mul_nonneg (Real.exp_pos _).le (fuel_nonneg _ _ _ _ _ _)

/-- Under the original nominal seed law, the single fixed time has
no layer-count loss. Internal screening and endpoint conditioning are
not used. This holds for every deterministic starting set. -/
theorem nominalHigh_le (hd : 2 ≤ d) (hinj : P.PortInj) (hw : ∀ y, 0 ≤ w y)
    (s : HState V d) (hs : P.Good s) (t : ℕ) (r : Fin (padExp t))
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hR : ∀ x, 4 * τ * (∑ y, green G d x y * Scored.charge w (insert y (G.neighborFinset y))) ≤ 1)
    (a : ℝ) : nominalHigh P s t r w a ≤ 2 * Real.exp (-(τ * a)) := by
  let f := pivotCost (G := G) w
  have hf : ∀ y, 0 ≤ f y := fun _ => Scored.charge_nonneg hw _
  have hc : ∀ b, 0 ≤ collect P f b := by
    intro b
    cases h : b.val with
    | none => simp [collect, h]
    | some h' => simpa only [collect, h, Option.map_some, Option.getD_some] using hf h'.x
  have hr (l : ℕ) (b : Slot P) : 4 * τ * raw (step P) (collect P f) l b ≤ 1 := by
    cases ht : b.val with
    | none => simp [collect_dead P f l ht]
    | some z =>
      exact (mul_le_mul_of_nonneg_left (raw_collect P hinj f hf l b ht)
        (by positivity : 0 ≤ 4 * τ)).trans (hR z.x)
  have hlaw := P.pexp_nomDecode_eq_words (by omega : 1 ≤ d) (rootDart s) (le_refl t)
    (fun q => expensive P w s t a (extPath q))
  simp only [expensive_ext] at hlaw
  calc
    _ ≤ pexp (P.nomSeedLaw (rootDart s) t)
          (fun σ => expensive P w s t a (P.nomDecode (rootDart s) t σ)) := by
      unfold nominalHigh pexp
      refine sum_le_sum fun σ _ => ?_
      have hn : 0 ≤ P.wS s t σ := pmass_nonneg (μ := P.nomSeedLaw (rootDart s) t)
        (fun i z => (seedLaw_pos _ _ i z).le) σ
      apply mul_le_mul_of_nonneg_left _ hn
      dsimp only [expensive]
      split
      · rename_i h
        exact le_of_eq (if_pos ⟨h.1,h.2.trans_le (cell_total_le_price P w hw s t r σ)⟩).symm
      · split <;> norm_num
    _ = _ := hlaw
    _ ≤ ∑ u : Fin t → Fin d, ((d:ℝ)⁻¹)^t * (Real.exp (-(τ * a)) *
          fuel (step P) (collect P f) τ t (start P s hs) u) :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
        (expensive_le P w s hs hinj hw hτ t a u) (by positivity)
    _ = Real.exp (-(τ*a)) * ∑ u : Fin t → Fin d, ((d:ℝ)⁻¹)^t *
          fuel (step P) (collect P f) τ t (start P s hs) u := by
      rw [mul_sum]
      exact sum_congr rfl fun u _ => mul_left_comm _ _ _
    _ ≤ _ := by
      rw [mul_comm 2]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (fuel_bound (step P) (collect P f) τ hd hc hτ hr t (start P s hs)).trans
        (by linarith only [hr t (start P s hs)])

/-- The cost of obtaining the legal low-score ticket on every
remaining positive tag, in the exact discard units of BranchMixed. -/
theorem discard_ticket_paid (hd : 2 ≤ d) (hinj : P.PortInj) (hw : ∀ y, 0 ≤ w y)
    (s : HState V d) (hs : P.Good s) (t : ℕ) (r : Fin (padExp t))
    (E : Extra P s t r) {τ : ℝ} (hτ : 0 ≤ τ)
    (hR : ∀ x, 4 * τ * (∑ y, green G d x y * Scored.charge w (insert y (G.neighborFinset y))) ≤ 1)
    (a b : ℝ) :
    Branch.discard P s t r (retainTicket P s t r E w a b) ≤
      Branch.discard P s t r E + 2 * Real.exp (-(τ * a)) + Real.exp (-b) :=
  (discard_ticket P s t r E w a b hinj (by omega) hs).trans
    (add_le_add (add_le_add le_rfl (nominalHigh_le P w hd hinj hw s hs t r hτ hR a)) le_rfl)

end CriticalCounting.ForecastSwap.LiftedPulse
