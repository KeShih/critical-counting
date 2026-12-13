import CriticalCounting.HardCore.Forecast.Chronology

/-!
# Physical log-vacancy pulses at a raw state (U16)

The exact vacancy change at one tested site is a sum of changes at the
ordered emitted sites, with deletion of the tested site on the other side
of each comparison.  Earlier emissions stay erased, including repetitions.
The nominal-list decoder below works before any legality restriction.

To return to the angular chart, expand at the d original children. Once
a fresh pivot hit is separated, the outside scalar is a divided difference
of a smooth function of the SUM of child log vacancies.  It has no
singularity at a dead child. The operator estimate for this multiplier and
the integrated pulse estimate are separate questions.

Integration notes (review). Status: exact real scalar identities at a fixed raw atom. There are no estimates and nothing is lifted, despite the module name. Proved: the deletion form ℓ(Y_v(S)) = log Z(S−v) − log Z(S) with ℓ = −2 log cosh; the order-exchange symmetry (`swap`); the ordered telescoping `pulses_eq`, which is the paper's (U16) identity (repetitions and erased sites contribute exactly and no distinctness is assumed); angF λ y = D(Σℓ(y_i)) with D(s) = arsinh(√λ e^{s/2}); and the exact parent change `value_change`, which is −Y on a fresh pivot hit and otherwise 1[v∉U]·sec(X_U, X_{U∪E})·Σ_i (ordered child pulse sums), for Good st and λ ≥ 0. The decoder gives `trace_set`: the ordered owned emissions of a supplied path have exactly the set Chronology.wordErase. With path j z := P.Xs s t (replaceBlock (positions r) σ j z) this is Chronology.erasures, but that instance is not stated, and the decoder is not connected to value_change, restart or PhysicalRoots.probe. `value`/`child_value` duplicate PhysicalRoots.kill/child_shrink and Scored.probe_eq_hc. The diagonal of `sec` is set to tanh(D(a))/2, but no theorem uses it or proves continuity. This is a route change from the paper's D.3 conversion (inverting the divided difference of ℓ on separated live/zero ranges). Its motivation, a holomorphic divided difference with |Θ| ≤ 1/2 on the strip and the stadium operator bound (1/2)((2/π+r)/(r−β))^{2d}, is argued only in the handoff note LiftedPulse.md and is not formalized; even the real bound 0 < sec ≤ 1/2 is not proved. Closes: the exact (U16) identity and the exact scalar angle-from-log-pulse identity. Still open: the lifted/complex multiplier bound, (U13) mask, (U15), (U17)–(U23) transport, the integrated pulse estimate, (U14), and the wiring to AllRoots/RootCap. No cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-lifted-pulse (sha256 e3043bd1...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastSwap.LiftedPulse

open Finset Real ForecastLayers.Dyadic.Chronology

/-- The log-vacancy coordinate, zero at a vacant or missing slot. -/
def ell (y : ℝ) : ℝ := -2 * log (cosh y)

@[simp] theorem ell_zero : ell 0 = 0 := by simp [ell]

def outer (lam s : ℝ) : ℝ := arsinh (√lam * exp (s / 2))

/-- The diagonal uses the continuous extension, not a zero default. -/
def sec (lam a b : ℝ) : ℝ :=
  if b = a then tanh (outer lam a) / 2
  else (outer lam b - outer lam a) / (b - a)

theorem sec_mul (lam a b : ℝ) :
    sec lam a b * (b - a) = outer lam b - outer lam a := by
  unfold sec
  split
  · subst b; simp
  · exact div_mul_cancel₀ _ (sub_ne_zero.mpr ‹b ≠ a›)

theorem outer_sum {d : ℕ} (lam : ℝ) (y : Fin d → ℝ) :
    angF lam y = outer lam (∑ i, ell (y i)) := by
  unfold outer angF
  rw [sum_div, Real.exp_sum]
  have hv (z : ℝ) : Real.exp (ell z / 2) = (Real.cosh z)⁻¹ := by
    rw [show ell z / 2 = -log (cosh z) by unfold ell; ring,
      Real.exp_neg, Real.exp_log (Real.cosh_pos z)]
  simp_rw [hv]

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} {lam : ℝ}

/-- The equality includes sites already absent from S. -/
theorem ell_angle (hl : 0 ≤ lam) (S : Finset V) (v : V) :
    ell (hcAngle G lam S v) = log (hcZ G lam (S.erase v)) - log (hcZ G lam S) := by
  have h := congrArg Real.log (cosh_sq_hcAngle (G := G) hl S v)
  rw [Real.log_pow, Real.log_div (hcZ_pos hl S).ne' (hcZ_pos hl _).ne'] at h
  norm_num at h
  unfold ell
  linarith only [h]

/-- Test joint vacancy in either order. No distinctness is required. -/
theorem swap (hl : 0 ≤ lam) (S : Finset V) (v w : V) :
    ell (hcAngle G lam (S.erase w) v) - ell (hcAngle G lam S v) =
      ell (hcAngle G lam (S.erase v) w) - ell (hcAngle G lam S w) := by
  simp only [ell_angle hl]
  rw [erase_right_comm (s := S) (a := w) (b := v)]
  ring

variable (G) in
/-- Ordered pulse sum: deleting v is the comparison, and w is the
current emission. S is updated after every emission. -/
def pulses (lam : ℝ) (v : V) : Finset V → List V → ℝ
  | _, [] => 0
  | S, w :: ws =>
    (ell (hcAngle G lam (S.erase v) w) - ell (hcAngle G lam S w)) +
      pulses lam v (S.erase w) ws

theorem pulses_eq (hl : 0 ≤ lam) (S : Finset V) (v : V) (l : List V) :
    pulses G lam v S l = ell (hcAngle G lam (S \ l.toFinset) v) -
      ell (hcAngle G lam S v) := by
  induction l generalizing S with
  | nil => simp [pulses]
  | cons w ws ih =>
    rw [pulses, ih, sdiff_cons, ← swap hl S v w]
    ring

variable (P : PortNumbering G d)

section Decoder

/-- Owner Chronology.emission, retaining the physical order. -/
def emitList : NState V d → NState V d → List V
  | some (v,b), some (u,_) =>
    let a : HState V d := ⟨∅, v, b⟩
    match P.slotOf a u with
    | none => []
    | some k => v :: ((P.slots a).take k).filterMap id
  | _, _ => []

omit [Fintype V] [DecidableRel G.Adj] in
theorem emitList_set (q r : NState V d) :
    (emitList P q r).toFinset = emission P q r := by
  rcases q with _ | ⟨v,b⟩ <;> rcases r with _ | ⟨u,c⟩
  · rfl
  · rfl
  · rfl
  · simp only [emitList, emission]
    cases P.slotOf ⟨∅,v,b⟩ u <;> simp

variable {m n : ℕ} {Ω : Fin m → Type*}
  (own : Fin n → Fin m) (path : ∀ j, Ω j → ℕ → NState V d)

/-- The fresh traversal can be sampled independently, even when the
same type occurs as a latent coordinate. Empty and rejected draws are
included. -/
def trace (j : Fin m) (a : Ω j) : List V :=
  (List.finRange n).flatMap fun i =>
    if own i = j then emitList P (path j a i.val) (path j a (i.val+1)) else []

omit [Fintype V] [DecidableRel G.Adj] in
theorem trace_set (j : Fin m) (a : Ω j) :
    (trace P own path j a).toFinset =
      wordErase own (fun i b => turns P (path i b)) j a := by
  ext v
  rw [List.mem_toFinset, trace, List.mem_flatMap, wordErase, mem_biUnion]
  constructor
  · rintro ⟨i,_,hi⟩
    by_cases h : own i = j
    · rw [if_pos h] at hi
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,?_⟩
      change v ∈ emission P (path j a i.val) (path j a (i.val+1))
      rwa [← emitList_set, List.mem_toFinset]
    · simp [h] at hi
  · rintro ⟨i,hi,he⟩
    refine ⟨i,List.mem_finRange i,?_⟩
    rw [if_pos (mem_filter.mp hi).2, ← List.mem_toFinset, emitList_set]
    exact he

end Decoder

section Graph

variable (G) in
/-- Uncut static row. The latent erasure does not alter the raw child map. -/
def value (lam : ℝ) : Option (HState V d) → Finset V → ℝ
  | none, _ => 0
  | some st, U => hcAngle G lam (st.S \ U) st.x

variable (G) in
def scan (lam : ℝ) : Option (HState V d) → Finset V → List V → ℝ
  | none, _, _ => 0
  | some st, U, l => pulses G lam st.x (st.S \ U) l

theorem scan_eq (hl : 0 ≤ lam) (o : Option (HState V d)) (U : Finset V) (l : List V) :
    scan G lam o U l =
      ell (value G lam o (l.toFinset ∪ U)) - ell (value G lam o U) := by
  cases o with
  | none => simp [scan, value]
  | some st =>
    have hs : (st.S \ U) \ l.toFinset = st.S \ (l.toFinset ∪ U) := by
      ext z; simp only [mem_sdiff, mem_union]; tauto
    rw [scan, pulses_eq hl, hs]
    rfl

theorem child_value (lam : ℝ) (st : HState V d) (U : Finset V) (i : Fin d) :
    value G lam (P.child st i) U =
      PortNumbering.stAngle G lam (P.child {st with S := st.S \ U} i) := by
  let a : HState V d := {st with S := st.S \ U}
  have he : P.childSet a i = P.childSet st i \ U := by
    have hs : P.slots a = P.slots st := rfl
    unfold PortNumbering.childSet
    rw [hs]
    ext w
    simp only [a, mem_sdiff, mem_erase]
    tauto
  have hn : P.slotNbr a i = P.slotNbr st i := rfl
  change _ = PortNumbering.stAngle G lam (P.child a i)
  unfold PortNumbering.child
  rw [hn, he]
  cases P.slotNbr st i with
  | none => rfl
  | some u =>
    simp only [Option.bind_some]
    by_cases hu : u ∈ P.childSet st i
    · by_cases h : u ∈ U
      · simp [hu, h, value, PortNumbering.stAngle, hcAngle]
      · simp [hu, h, value, PortNumbering.stAngle]
    · simp [hu, value, PortNumbering.stAngle]

/-- Full hypothetical children at BEFORE and AFTER bases. -/
def input (lam : ℝ) (st : HState V d) (U : Finset V) : ℝ :=
  ∑ i, ell (value G lam (P.child st i) U)

def alive (v : V) (U : Finset V) : ℝ := if v ∈ U then 0 else 1

theorem value_eq (hl : 0 ≤ lam) {st : HState V d} (hs : P.Good st) (U : Finset V) :
    value G lam (some st) U = alive st.x U * outer lam (input P lam st U) := by
  by_cases h : st.x ∈ U
  · simp [value, hcAngle, h, alive]
  · let a : HState V d := {st with S := st.S \ U}
    have ha : P.Good a := ⟨mem_sdiff.mpr ⟨hs.1,h⟩, fun v hv hmem =>
      hs.2 v hv (mem_sdiff.mp hmem).1⟩
    rw [alive, if_neg h, one_mul, value]
    change hcAngle G lam a.S a.x = _
    rw [P.gibbs hl ha, outer_sum]
    unfold input
    simp_rw [child_value]
    rfl

def multiplier (lam : ℝ) (st : HState V d) (l : List V) (U : Finset V) : ℝ :=
  alive st.x U * sec lam (input P lam st U) (input P lam st (l.toFinset ∪ U))

/-- The exact physical angular change. Fresh hits short-circuit at the
parent. In the other branch only one smooth multiplier is needed, and
the d child terms already are the ordered U16 pulse sums. -/
theorem value_change (hl : 0 ≤ lam) {st : HState V d} (hs : P.Good st)
    (U : Finset V) (l : List V) :
    value G lam (some st) (l.toFinset ∪ U) - value G lam (some st) U =
      if st.x ∈ l.toFinset then -value G lam (some st) U else
        multiplier P lam st l U * ∑ i, scan G lam (P.child st i) U l := by
  by_cases hh : st.x ∈ l.toFinset
  · rw [if_pos hh]
    have hz : value G lam (some st) (l.toFinset ∪ U) = 0 := by
      rw [value_eq P hl hs]
      simp [alive, hh]
    rw [hz, zero_sub]
  · rw [if_neg hh, value_eq P hl hs, value_eq P hl hs]
    have hv : alive st.x (l.toFinset ∪ U) = alive st.x U := by simp [alive, hh]
    have hdif : (∑ i, scan G lam (P.child st i) U l) =
        input P lam st (l.toFinset ∪ U) - input P lam st U := by
      simp only [input, scan_eq hl, sum_sub_distrib]
    rw [hv, hdif, multiplier, mul_assoc, sec_mul]
    ring

end Graph

end CriticalCounting.ForecastSwap.LiftedPulse
