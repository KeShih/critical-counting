import CriticalCounting.HardCore.Walk.Entropy
import CriticalCounting.HardCore.Walk.GreenCut

/-!
# Pre-slot charged windows: an anytime form of the Appendix C.2 bound

The raw kernel extends histories by one letter at a time. The ticket at
arrival i is the conditional probability of the next h-slot failure,
computed on the prefix of length i (before the next draw). We stop
charging on the predictable threshold W_i ≥ β. This gives one entropy
estimate for ALL terminal prefixes at once. The additive correction is
min(h,m+1), not a factor depending on the number of terminal prefixes.

The application counts ordered long-lag pairs with multiplicity via
greenCap, including the diagonal at length zero. It takes the deterministic
strip-to-window comparison as input. No endpoint tilt or conditioning
on a future valid suffix enters the law in any theorem here.

Integration notes (review). Scope relative to the paper. This module covers the probabilistic half of (G4) in Appendix C.2 (paper lines 776–788). `anytime` is the window-entropy bound behind "Σ_i p_i ≤ Pr on surviving words … pay the last l rows directly". It holds for an arbitrary finite-alphabet kernel and an arbitrary event A, which may be chosen retrospectively. Its additive correction is min(h, m+1). The paper unions over residues and over lengths; the theorem removes both unions. Only the union over tested scales remains, at cost |S|e^{-u} (`anytime_family`). `orderedLag G d b r m x` is the left-hand side of (G4) for the word x_0..x_m: closed neighbourhoods with multiplicity, inclusive cap 4r, cutoff |i−j| > b. Window width l = 4r+2. `orderedLag_eq_twice` is the paper's "reversal". Hypotheses: `orderedLag_tail` assumes the deterministic stripping comparison `hstrip` on live prefixes satisfying an arbitrary `Good`: lowerLag ≤ base + gain·W_{m+1}. This is the whole deterministic half of (G4) and it is NOT proved in Lean. In the intended instance, `Good` is the G2 event "realized profile sup_y Σ_j G(y,N_j) ≤ P₀", with κ = `slotKernel d`, X = (foldl P.nomMove q₀).map Prod.fst, d ≥ 2 and PortInj. The paper's argument then suggests base = D·P₀ and gain = D·P₀·d/(d−1), using m+1 ≤ n (pivots are distinct) and n·d^{-⌊b/2⌋} ≤ 1. Those constants are argued on paper only. The neighbour shift needed inside the argument is already `Geometry.G3_nbhd`, with K = d + (d+1)/d. Trivial choices also satisfy `hstrip` (Good = False, or a huge base), so the theorem has content only for the intended instance. The probability of ¬Good must be paid separately, for example by reserving a factor 2. That probability rests on the deterministic half of (G2) and on the first moment behind `ScoreExp`, both unproved. Not covered: an identification of the raw slot-word law used here (`Entropy.ex` with `slotKernel`/`nomMove`) with `Geometry.runProb`/`word` or with `Seeds.Nominal.nomRun`; the loose-root kernel with d+1 slots; monotonicity of the lag sum from some prefix to the final word; and the profile disjunct. Hence `Geometry.G4Claim` is not discharged, even conditionally. (G5) is not covered. No cost model is involved; `slotKernel` and `nomMove` appear only as the intended specialisation. Duplication: `closedMass` equals Σ_{u∈Geometry.nbhd x, v∈nbhd y} `Geometry.greenLe G d R u v`, because `greenCap` = `greenLe` by rfl. `orderedLag … m (fun i => w[i])` equals `Geometry.pairSum G d b (4r) w` when w.length = m+1. `closedMass_symm` follows from `greenLe_symm`. `bareLive`/`pivots` are a third encoding of the bare run, after Geometry `ext`/`word` and Seeds.Nominal. Keep one copy of each when the lanes merge, and add the rfl bridges.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-pre-slot (sha256 a6826ddc...); rechecked here.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace CriticalCounting.HardCore.Walk.PreSlot
open CriticalCounting.HardCore.Walk.Entropy

variable {α : Type*} [Fintype α]
  (κ : List α → α → ℝ) (h : ℕ) (bad : ℕ → List α → Prop)

/-- Marks strictly before arrival t. The next departure slot, indexed t, has not been drawn. -/
def loadBefore (t : ℕ) (ω : List α) : ℝ :=
  ∑ i ∈ range t, cw κ h bad i (ω.take i)

/-- A test on the pre-slot prefix, not on its yet undrawn continuation. -/
private def guarded (β : ℝ) (i : ℕ) (s : List α) : Prop :=
  loadBefore κ h bad i s < β ∧ bad i s

variable {κ h bad} {β : ℝ}

lemma loadBefore_take (i : ℕ) (ω : List α) :
    loadBefore κ h bad i (ω.take i) = loadBefore κ h bad i ω := by
  unfold loadBefore
  refine sum_congr rfl ?_
  intro j hj
  rw [List.take_take, min_eq_left (mem_range.1 hj).le]

lemma loadBefore_append {i : ℕ} {s : List α} (hs : i ≤ s.length) (v : List α) :
    loadBefore κ h bad i (s ++ v) = loadBefore κ h bad i s := by
  unfold loadBefore
  refine sum_congr rfl ?_
  intro j hj
  rw [List.take_append_of_le_length ((mem_range.1 hj).le.trans hs)]

private lemma guarded_cw (hκ : IsKernel κ) {i : ℕ} {s : List α} (hs : i ≤ s.length) :
    cw κ h (guarded κ h bad β) i s =
      if loadBefore κ h bad i s < β then cw κ h bad i s else 0 := by
  by_cases hlt : loadBefore κ h bad i s < β
  · rw [if_pos hlt]
    unfold cw
    refine ex_congr _ _ ?_
    intro v _
    simp only [guarded, loadBefore_append hs, hlt, true_and]
  · rw [if_neg hlt, ← ex_const hκ h s (0 : ℝ)]
    unfold cw
    refine ex_congr _ _ ?_
    intro v _
    simp only [guarded, loadBefore_append hs, hlt, false_and, if_false]

private lemma mark_nonneg (hκ : IsKernel κ) (i : ℕ) (s : List α) :
    0 ≤ cw κ h bad i s := by
  unfold cw
  exact ex_nonneg hκ _ _ fun _ _ => by split_ifs <;> norm_num

lemma loadBefore_mono (hκ : IsKernel κ) {i j : ℕ} (hij : i ≤ j) (ω : List α) :
    loadBefore κ h bad i ω ≤ loadBefore κ h bad j ω :=
  sum_le_sum_of_subset_of_nonneg (range_mono hij) fun _ _ _ => mark_nonneg hκ _ _

/-- The last k excluded starts each cost at most one, even when their
windows run past the end of the available history. -/
lemma loadBefore_add_le (hκ : IsKernel κ) (i k : ℕ) (ω : List α) :
    loadBefore κ h bad (i+k) ω ≤ loadBefore κ h bad i ω + k := by
  unfold loadBefore
  rw [sum_range_add]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _j ∈ range k, (1 : ℝ) := sum_le_sum fun _ _ => cw_le_one hκ _ _
    _ = (k : ℝ) := by simp

/-- An alarm at m forces cutoff at every index t with t+h>m.
No measurability of the alarm time is required here. -/
lemma cutoff_of_cross (hκ : IsKernel κ) {ω : List α} {m t : ℕ}
    (hcross : β + (min h (m+1) : ℕ) ≤ loadBefore κ h bad (m+1) ω)
    (ht : m+1 ≤ t+h) : β ≤ loadBefore κ h bad t ω := by
  rcases le_total h (m+1) with hsmall | hlarge
  · rw [min_eq_left hsmall] at hcross
    exact le_of_add_le_add_right
      (hcross.trans ((loadBefore_mono hκ ht ω).trans (loadBefore_add_le hκ t h ω)))
  · rw [min_eq_right hlarge] at hcross
    have hz := loadBefore_add_le (bad := bad) (h := h) hκ 0 (m+1) ω
    rw [zero_add] at hz
    have hbase : β ≤ loadBefore κ h bad 0 ω := le_of_add_le_add_right (hcross.trans hz)
    exact hbase.trans (loadBefore_mono hκ (Nat.zero_le _) ω)

/-- The guarded process accumulates at least min(β, W_i). -/
private lemma guarded_lower (hκ : IsKernel κ) (ω : List α) {i : ℕ} (hi : i ≤ ω.length) :
    min β (loadBefore κ h bad i ω) ≤ loadBefore κ h (guarded κ h bad β) i ω := by
  induction i with
  | zero => simpa only [loadBefore, range_zero, sum_empty] using (min_le_right β (0 : ℝ))
  | succ i ih =>
    have hi' : i ≤ ω.length := by omega
    have hs : i ≤ (ω.take i).length := le_of_eq (by rw [List.length_take, min_eq_left hi'])
    have step (E : ℕ → List α → Prop) :
        loadBefore κ h E (i+1) ω = loadBefore κ h E i ω + cw κ h E i (ω.take i) :=
      sum_range_succ _ _
    rw [step, step (guarded κ h bad β), guarded_cw hκ hs, loadBefore_take]
    have prev := ih hi'
    by_cases hlt : loadBefore κ h bad i ω < β
    · rw [if_pos hlt]
      rw [min_eq_right hlt.le] at prev
      exact (min_le_right _ _).trans (add_le_add prev le_rfl)
    · rw [if_neg hlt, add_zero]
      rw [min_eq_left (le_of_not_gt hlt)] at prev
      exact (min_le_left _ _).trans prev

/-- Raw anytime alarm: A may select any subevent, even retrospectively.
No factor T or h is paid outside the exponential. -/
theorem anytime (hκ : IsKernel κ) (hh : 1 ≤ h) (T : ℕ) (β : ℝ)
    (A : List α → Prop) [decA : DecidablePred A]
    (hA : ∀ ω : List α, ω.length = T → A ω → ∃ m ≤ T,
      (∀ i, i + h ≤ m → ¬bad i (ω.take (i+h))) ∧
      β + (min h (m+1) : ℕ) ≤ loadBefore κ h bad (m+1) ω) :
    ex κ T [] (fun ω => if A ω then 1 else 0) ≤ exp (-(β / h)) := by
  refine entropy_step (bad := guarded κ h bad β) hκ hh T A β ?_
  intro ω hω ha
  obtain ⟨m, hm, hgood, hcross⟩ := hA ω hω ha
  constructor
  · intro i hi hg
    by_cases he : i + h ≤ m
    · exact hgood i he hg.2
    · have hcut := cutoff_of_cross hκ hcross (t := i) (by omega)
      have htake : loadBefore κ h bad i (ω.take (i+h)) = loadBefore κ h bad i ω := by
        unfold loadBefore
        refine sum_congr rfl ?_
        intro j hj
        have := mem_range.1 hj
        rw [List.take_take, min_eq_left (by omega)]
      have hbefore := hg.1
      rw [htake] at hbefore
      exact (not_lt_of_ge hcut) hbefore
  · have hcut := cutoff_of_cross hκ hcross (t := T+1-h) (by omega)
    have hstop := guarded_lower (h := h) (bad := bad) (β := β) hκ ω
      (i := T+1-h) (by omega)
    rw [min_eq_left hcut] at hstop
    exact hstop

/-- Bare failure: a start that is already dead pays zero; otherwise test
the window end. In use, live is prefix closed. -/
def rawFailure (live : List α → Prop) (i : ℕ) (s : List α) : Prop :=
  live (s.take i) ∧ ¬ live s

theorem mark_at_start (hκ : IsKernel κ) (live : List α → Prop) (h : ℕ) (s : List α) :
    cw κ h (rawFailure live) s.length s =
      if live s then ex κ h s (fun v => if ¬ live v then 1 else 0) else 0 := by
  by_cases hs : live s
  · rw [if_pos hs]
    unfold cw
    refine ex_congr _ _ ?_
    intro v _
    simp only [rawFailure, List.take_left, hs, true_and]
  · rw [if_neg hs, ← ex_const hκ h s (0 : ℝ)]
    unfold cw
    refine ex_congr _ _ ?_
    intro v _
    simp only [rawFailure, List.take_left, hs, false_and, if_false]

/-- One union over scales. The selected event A is only bounded from above;
its probability is never used to renormalize the marks. -/
theorem anytime_family (hκ : IsKernel κ) (live : List α → Prop) (T : ℕ) (u : ℝ)
    (scales : Finset ℕ) (width : ℕ → ℕ) (hw : ∀ r ∈ scales, 1 ≤ width r)
    (A : List α → Prop) [decA : DecidablePred A]
    (hA : ∀ ω : List α, ω.length = T → A ω → ∃ r ∈ scales, ∃ m ≤ T,
      (∀ i ≤ m, live (ω.take i)) ∧
      ((width r : ℝ) * (u+1)) ≤ loadBefore κ (width r) (rawFailure live) (m+1) ω) :
    ex κ T [] (fun ω => if A ω then 1 else 0) ≤ scales.card * exp (-u) := by
  let E (r : ℕ) (ω : List α) : Prop := ∃ m ≤ T,
      (∀ i ≤ m, live (ω.take i)) ∧
      ((width r : ℝ) * (u+1)) ≤ loadBefore κ (width r) (rawFailure live) (m+1) ω
  have hsingle : ∀ r ∈ scales,
      ex κ T [] (fun ω => if E r ω then 1 else 0) ≤ exp (-u) := by
    intro r hr
    have hpos : 0 < (width r : ℝ) := by exact_mod_cast hw r hr
    have he : (u * (width r : ℝ)) / width r = u := mul_div_cancel_right₀ _ hpos.ne'
    have hh := anytime (bad := rawFailure live) hκ (hw r hr) T (u * width r) (E r)
      (decA := fun _ => inferInstance)
    rw [he] at hh
    apply hh
    intro ω _ hω
    obtain ⟨m, hm, hprefix, hmass⟩ := hω
    refine ⟨m, hm, fun i hi hfail => hfail.2 (hprefix _ hi), ?_⟩
    have hmin : ((min (width r) (m+1) : ℕ) : ℝ) ≤ width r :=
      by exact_mod_cast min_le_left (width r) (m+1)
    calc
      _ ≤ u * (width r : ℝ) + width r := add_le_add le_rfl hmin
      _ = (width r : ℝ) * (u+1) := by ring
      _ ≤ _ := hmass
  calc
    _ ≤ ex κ T [] (fun ω => ∑ r ∈ scales, if E r ω then 1 else 0) := by
      refine ex_mono hκ _ _ ?_
      intro v hv
      simp only [List.nil_append]
      by_cases ha : A v
      · rw [if_pos ha]
        obtain ⟨r, hr, h⟩ := hA v hv ha
        have hs := single_le_sum (s := scales)
          (f := fun i => if E i v then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hr
        rw [if_pos (show E r v from h)] at hs
        exact hs
      · rw [if_neg ha]
        exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    _ = ∑ r ∈ scales, ex κ T [] (fun ω => if E r ω then 1 else 0) :=
      ex_sum scales T [] (fun r ω => if E r ω then 1 else 0)
    _ ≤ ∑ _r ∈ scales, exp (-u) := sum_le_sum hsingle
    _ = scales.card * exp (-u) := by rw [sum_const, nsmul_eq_mul]

/-- The uniform nonreverse-slot tape includes all d slots, including missing ones. -/
def slotKernel (d : ℕ) : List (Fin d) → Fin d → ℝ := fun _ _ => (d : ℝ)⁻¹

theorem slotKernel_valid {d : ℕ} (hd : 1 ≤ d) : IsKernel (slotKernel d) := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨fun _ _ => inv_nonneg.2 hd0.le, ?_⟩
  intro s
  simp only [slotKernel, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hd0.ne']

section Geometry
variable {V : Type*}

/-- For a directed start q0 and a slot word s (oldest departure first), take
X s = (s.foldl P.nomMove q0).map Prod.fst. Thus a missing slot gives none;
the only other rejection below is a repeated vertex. No sibling erasures. -/
def bareLive (X : List α → Option V) (ω : List α) : Prop :=
  (∀ i ≤ ω.length, X (ω.take i) ≠ none) ∧
    (∀ i j : ℕ, i < j → j ≤ ω.length → X (ω.take i) ≠ X (ω.take j))

omit [Fintype α] in
lemma bareLive_take {X : List α → Option V} {ω : List α} (hω : bareLive X ω) (k : ℕ) :
    bareLive X (ω.take k) := by
  constructor
  · intro i hi
    rw [List.length_take] at hi
    rw [List.take_take, min_eq_left (le_min_iff.mp hi).1]
    exact hω.1 i (le_min_iff.mp hi).2
  · intro i j hij hj
    rw [List.length_take] at hj
    have hjk := (le_min_iff.mp hj).1
    rw [List.take_take, min_eq_left (hij.le.trans hjk), List.take_take, min_eq_left hjk]
    exact hω.2 i j hij (le_min_iff.mp hj).2

/-- x₀ only fills unused/dead coordinates; all graph tests below require
a live prefix through the last index they use. -/
def pivots (X : List α → Option V) (x₀ : V) (ω : List α) (i : ℕ) : V :=
  (X (ω.take i)).getD x₀

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (d : ℕ)

/-- Closed neighborhoods keep multiplicity across indices and retain
length-zero paths, even though the pivot sequence itself is simple. -/
def closedMass (R : ℕ) (x y : V) : ℝ :=
  ∑ p ∈ insert x (G.neighborFinset x), ∑ q ∈ insert y (G.neighborFinset y),
    greenCap G d R p q

lemma closedMass_symm (R : ℕ) (x y : V) : closedMass G d R x y = closedMass G d R y x := by
  unfold closedMass
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => greenCap_symm R p q

/-- The one-sided sum controlled by stripping the descending spine run. -/
def lowerLag (b r m : ℕ) (z : ℕ → V) : ℝ :=
  ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
    if j+b < i then closedMass G d (4*r) (z i) (z j) else 0

/-- The ordered-pair lag statistic F_{4r} in (G4). -/
def orderedLag (b r m : ℕ) (z : ℕ → V) : ℝ :=
  ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
    if j+b < i ∨ i+b < j then closedMass G d (4*r) (z i) (z j) else 0

theorem orderedLag_eq_twice (b r m : ℕ) (z : ℕ → V) :
    orderedLag G d b r m z = 2 * lowerLag G d b r m z := by
  have rev : (∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
      if i+b < j then closedMass G d (4*r) (z i) (z j) else 0) =
      lowerLag G d b r m z := by
    rw [sum_comm]
    unfold lowerLag
    refine sum_congr rfl ?_
    intro i _
    refine sum_congr rfl ?_
    intro j _
    rw [closedMass_symm G d (4*r) (z j) (z i)]
  calc
    _ = ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
        ((if j+b < i then closedMass G d (4*r) (z i) (z j) else 0) +
         (if i+b < j then closedMass G d (4*r) (z i) (z j) else 0)) := by
      unfold orderedLag
      refine sum_congr rfl ?_
      intro i _
      refine sum_congr rfl ?_
      intro j _
      by_cases h : j+b < i
      · simp [h, show ¬i+b < j by omega]
      · simp [h]
    _ = _ := by
      simp only [sum_add_distrib]
      exact (congrArg (lowerLag G d b r m z + ·) rev).trans (two_mul _).symm

/-- Single downstream G4 seam. Given a deterministic one-sided comparison
on good realized words, simultaneous control costs one exponential per
tested scale and no factor for the time horizon. Good may use the whole
word. It never changes the conditional prediction or the raw kernel. -/
theorem orderedLag_tail (hκ : IsKernel κ) (b T : ℕ) (scales : Finset ℕ)
    (X : List α → Option V) (x₀ : V) (Good : ℕ → List α → Prop)
    (base gain u : ℝ) (hg : 0 ≤ gain)
    (hstrip : ∀ ω : List α, ω.length = T → ∀ r ∈ scales, ∀ m ≤ T,
      bareLive X (ω.take m) → Good m ω →
      lowerLag G d b r m (pivots X x₀ ω) ≤
        base + gain * loadBefore κ (4*r+2) (rawFailure (bareLive X)) (m+1) ω) :
    ex κ T [] (fun ω => if ∃ r ∈ scales, ∃ m ≤ T, bareLive X (ω.take m) ∧ Good m ω ∧
        2 * (base + gain * (((4*r+2 : ℕ) : ℝ) * (u+1))) <
          orderedLag G d b r m (pivots X x₀ ω) then 1 else 0) ≤
      scales.card * exp (-u) := by
  refine anytime_family hκ (bareLive X) T u scales (fun r => 4*r+2)
    (fun _ _ => by omega)
    (fun ω => ∃ r ∈ scales, ∃ m ≤ T, bareLive X (ω.take m) ∧ Good m ω ∧
      2 * (base + gain * (((4*r+2 : ℕ) : ℝ) * (u+1))) <
        orderedLag G d b r m (pivots X x₀ ω))
    (decA := fun _ => inferInstance) ?_
  intro ω hω ha
  obtain ⟨r, hr, m, hm, hlive, hgood, hlarge⟩ := ha
  refine ⟨r, hr, m, hm, ?_, ?_⟩
  · intro i hi
    simpa only [List.take_take, min_eq_left hi] using bareLive_take hlive i
  · have hdet := hstrip ω hω r hr m hm hlive hgood
    rw [orderedLag_eq_twice] at hlarge
    by_contra hn
    have hle := le_of_not_ge hn
    exact (not_le_of_gt hlarge) (mul_le_mul_of_nonneg_left
      (hdet.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hg))) (by norm_num))

end Geometry
end CriticalCounting.HardCore.Walk.PreSlot
