import CriticalCounting.HardCore.Forecast.PulseColumns

/-!
# The hypothesis `hlog` of `PulseColumns.columns_of_transport` as a column estimate

Paper (App. D.3, (U14), line ~1376):

> For either lift, let Z_{pχ} be the lifted angular change at v on adding all fresh erasures
> to D_p ∪ U. Then  Σ_p P(p) ∫ ‖Z_{pχ} u‖² dχ ≤ p‖u‖².

and (U16), line ~1395:

> For ℓ(Y) = log q = −2 log cosh Y denote the changes by δ_t, δ_ti … The total change of log
> vacancy at v is exactly Σ_t (δ_t + Σ_{i<J_t} δ_ti).

The downstream consumer is the hypothesis `hlog` of
`AllStart.columns_of_transport` (HardCore/Forecast/PulseColumns.lean). This file states it
precisely and identifies it on the existing objects.

Main results.
* `logWord_eq` / `logCost_eq`: the `hlog` integrand `logCost P H J L μ α k t` is *exactly* the
  column cost (plus lift, empty spike `u = δ_∅`) of the ℓ-transformed change
  `unionChange J (ℓ ∘ atRow P H t)` of the row field. So `hlog` is (U14) for the log-vacancy
  field (the quantity bounded by (U16)–(U21) before the paper's "conversion back to angle").
* `logWord_pulses` (lifted (U16)): the tested log change is the sum, over the positions of the
  ordered emission list, of the lifted ordered pulse vertices `pulseVertex` (each pulse
  compares the model with the tested site `v` deleted or not, with all earlier emissions of
  the word erased; repetitions and erased sites included).
* `HlogInput A R γ β K W`: verbatim the hypothesis `hlog` of `columns_of_transport`, and
  `HlogEll`, the same statement written with the ℓ-field (`hlogInput_iff`).
* `columns_of_hlogInput`: `columns_of_transport` with `hlog := HlogInput`.
* **(U14) ⇒ hlog** (`hlogInput_of_angleColumn`): the angular column estimate `AngleColumn`
  (the integrand of `ColumnStep`, i.e. (U14) at the plus lift and `u = δ_∅`, with its own
  bound `K'`; `ColumnStep A R γ β K` is `AngleColumn … K K`) together with a
  lifted multiplier bound `Mult … C` for the divided difference `ellSec` of ℓ on the row
  values (`EllMult`) gives `HlogInput` with `W = C·K'`. The horizon `st.S.card + 1` of `hlog`
  costs nothing (`AllStart.all_depths`).

Deviations. (U14) is used only at the plus lift and the empty spike (as downstream needs);
the paper's minus lift and general `u` are not stated. The multiplier hypothesis `EllMult` is
the analogue for ℓ of the `hmult`/`sec` multiplier of `columns_of_transport` (discharged there
via `SecantTuple.factor_mult` from a scalar `Contour.family` membership); for `ellSec` no such
discharge is written here. `hlogInput_of_angleColumn` cannot be used to *prove* `ColumnStep`
(it would be circular: `columns_of_transport` loses `C·d²`); it is the "(U14) ⇒ hlog" link,
showing `hlog` is no stronger than angular (U14) up to the ℓ-secant multiplier.

Review note (adversarial referee, 2026-12-13). `HlogInput` is verbatim `hlog`, and
`columns_of_hlogInput` passes it through. `logCost_eq`, `hlogInput_iff` and `logWord_pulses` are
identities. `hlogInput_of_angleColumn` needs `AngleColumn` and `EllMult` (for all `H` and all
slots), and `EllMult` is not discharged; its label "(U14) ⇒ hlog" means "a ColumnStep-shaped
angular column plus `EllMult` ⇒ hlog".
-/

noncomputable section

open Finset

namespace CriticalCounting.HardCore.D3

open CriticalCounting.ForecastSwap CriticalCounting.ForecastSwap.LiftedPulse
  CriticalCounting.ForecastSwap.RawSpike CriticalCounting.Triangular
  CriticalCounting.RawRowTrial

section Generic

variable {m : ℕ} {Ω : Fin m → Type*}
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (H : Finset V)
  (J : ∀ j, Ω j → Finset V) (L : ∀ j, Ω j → List V)

/-- The log-vacancy row field `U ↦ ℓ(Y_v(S ∖ (H ∪ U)))` at a raw slot. -/
def ellRow (t : Slot P) (U : Finset V) : ℝ := ell (atRow P H t U)

/-- The `hlog` integrand's word is the ℓ-transformed fresh change of the row field. -/
theorem logWord_eq (hd : 2 ≤ d) (hl : ∀ j a, (L j a).toFinset = J j a) (t : Slot P) :
    logWord P H J L t = unionChange J (ellRow P H t) := by
  funext j a T x
  have h := scan_eq (G := G) (lamC_pos hd).le t.val (H ∪ T.biUnion fun i => J i (x i)) (L j a)
  rw [hl j a, union_left_comm (J j a) H] at h
  simpa only [logWord, unionField, unionChange, ellRow, atRow] using h

variable [∀ j, Fintype (Ω j)]

theorem logCost_eq (hd : 2 ≤ d) (hl : ∀ j a, (L j a).toFinset = J j a)
    (μ : ∀ j, Ω j → ℝ) (α : ℝ) (k : ℕ) (t : Slot P) :
    logCost P H J L μ α k t = columnCost μ α k (unionChange J (ellRow P H t)) := by
  rw [logCost, logWord_eq P H J L hd hl]

end Generic

section Pulses

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ}

variable (G) in
/-- The ordered pulses of (U16) as a list: entry `k` compares deleting the tested site `v`
or not, at the `k`-th emission, with all earlier emissions erased. -/
def pulseList (lam : ℝ) (v : V) : Finset V → List V → List ℝ
  | _, [] => []
  | S, w :: ws => (ell (hcAngle G lam (S.erase v) w) - ell (hcAngle G lam S w)) ::
      pulseList lam v (S.erase w) ws

theorem pulseList_length (lam : ℝ) (v : V) (S : Finset V) (l : List V) :
    (pulseList G lam v S l).length = l.length := by
  induction l generalizing S with
  | nil => rfl
  | cons w ws ih => simp [pulseList, ih]

theorem pulses_sum (lam : ℝ) (v : V) (S : Finset V) (l : List V) :
    pulses G lam v S l = ∑ k ∈ range l.length, (pulseList G lam v S l).getD k 0 := by
  induction l generalizing S with
  | nil => simp [pulses, pulseList]
  | cons w ws ih =>
    rw [List.length_cons, sum_range_succ', pulses, ih]
    simp [pulseList, add_comm]

variable {m : ℕ} {Ω : Fin m → Type*} (P : PortNumbering G d) (H : Finset V)
  (J : ∀ j, Ω j → Finset V) (L : ∀ j, Ω j → List V)

/-- The lifted `k`-th ordered pulse of the fresh word `(j, a)` at the raw row `t` (a vertex
of the triangular space: a function of the latent activation set and draw). -/
def pulseVertex (t : Slot P) (j : Fin m) (a : Ω j) (k : ℕ) : Vertex Ω :=
  unionField J fun U => match t.val with
    | none => 0
    | some st => (pulseList G (lamC d) st.x (st.S \ (H ∪ U)) (L j a)).getD k 0

/-- **Lifted (U16).** The tested log change of the word is the sum of its ordered lifted
pulses, over all positions of the emission list. -/
theorem logWord_pulses (t : Slot P) (j : Fin m) (a : Ω j) :
    logWord P H J L t j a = ∑ k ∈ range (L j a).length, pulseVertex P H J L t j a k := by
  funext T x
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [logWord, unionField, pulseVertex]
  cases t.val with
  | none => simp [scan]
  | some st => simp only [scan]; exact pulses_sum _ _ _ _

end Pulses

section Secant

/-- Divided difference of ℓ = −2 log cosh, with the derivative on the diagonal. -/
def ellSec (a b : ℝ) : ℝ := if b = a then -2 * Real.tanh a else (ell b - ell a) / (b - a)

theorem ellSec_mul (a b : ℝ) : ellSec a b * (b - a) = ell b - ell a := by
  unfold ellSec
  split
  · subst b; simp
  · exact div_mul_cancel₀ _ (sub_ne_zero.mpr ‹b ≠ a›)

variable {m : ℕ} {Ω : Fin m → Type*}
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (H : Finset V)
  (J : ∀ j, Ω j → Finset V)

/-- The ℓ-secant multiplier of the fresh change at a row, as a vertex. -/
def ellSecVertex (t : Slot P) (j : Fin m) (a : Ω j) : Vertex Ω := fun T x =>
  ellSec (atRow P H t (T.biUnion fun i => J i (x i)))
    (atRow P H t (J j a ∪ T.biUnion fun i => J i (x i)))

omit [Fintype V] in
theorem change_scoped (F : Finset V → ℝ) (j : Fin m) (a : Ω j) :
    Scoped (unionChange J F j a) := by
  intro T x y he
  have hu : T.biUnion (fun u => J u (x u)) = T.biUnion (fun u => J u (y u)) :=
    biUnion_congr rfl (fun u hu => congrArg (J u) (he u hu))
  simp only [unionChange, unionField, hu]

theorem ell_change_mul (t : Slot P) (j : Fin m) (a : Ω j) :
    unionChange J (ellRow P H t) j a =
      ellSecVertex P H J t j a * unionChange J (atRow P H t) j a := by
  funext T x
  simp only [unionChange, unionField, ellRow, Pi.mul_apply, ellSecVertex]
  rw [ellSec_mul]

variable [∀ j, Fintype (Ω j)]

/-- The lifted multiplier hypothesis for the ℓ-secant at one row (positive-mass words only). -/
def EllMult (μ : ∀ j, Ω j → ℝ) (α : ℝ) (k : ℕ) (C : ℝ) (t : Slot P) : Prop :=
  ∀ j a, 0 < μ j a → Mult μ α k C (ellSecVertex P H J t j a)

/-- One row: the log column is at most `C` times the angular column. -/
theorem ellCost_le {μ : ∀ j, Ω j → ℝ} (hμ : ∀ j a, 0 ≤ μ j a) {α : ℝ} (hα : 0 < α) {k : ℕ} {C : ℝ}
    (t : Slot P) (h : EllMult P H J μ α k C t) :
    columnCost μ α k (unionChange J (ellRow P H t)) ≤
      C * columnCost μ α k (unionChange J (atRow P H t)) := by
  unfold columnCost
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rcases (hμ j a).eq_or_lt with hz | hp
  · rw [← hz]; simp
  have hc := cost_product hα (h j a hp) (change_scoped J (atRow P H t) j a)
  rw [← ell_change_mul] at hc
  change μ j a * cost μ α k _ ≤ C * (μ j a * cost μ α k _)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc hp.le

end Secant

section RawLinear

variable {d : ℕ} {S : Type*}

theorem raw_const_mul (child : S → Fin d → S) (r : ℝ) (f : S → ℝ) (n : ℕ) (s : S) :
    raw child (fun t => r * f t) n s = r * raw child f n s := by
  induction n generalizing s with
  | zero => simp [raw]
  | succ n ih => simp only [raw, ih, AngularLoss.slotAvg_mul, mul_add]

end RawLinear

section Downstream

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} {P : PortNumbering G d}

open CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored.AllStart
  CriticalCounting.ForecastLayers CriticalCounting.Integration CriticalCounting.Fourier
  CriticalCounting.ForecastLayers.Dyadic.Chronology
  CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored
  CriticalCounting.ForecastLayers.Dyadic.Branch.Physical
  CriticalCounting.ForecastLayers.Dyadic.Branch CriticalCounting.ForecastLayers.Dyadic
  CriticalCounting.Seeds

variable {s : HState V d} {t : ℕ} {r : Fin (PortNumbering.padExp t)}
  {c : Coarse P s t r} {E : Extra P s t r} {v : ℝ}
  (A : Certificate P s t r c E v) (R : ℕ) (γ β K : ℝ)

/-- **The hypothesis `hlog` of `columns_of_transport`, verbatim.** It is the (U14) column for
the log-vacancy field of every admitted row, one raw layer deeper than `ColumnStep`, at every
grade `q < R`, under the lower-order induction hypotheses only. -/
def HlogInput (W : ℝ) : Prop :=
  ∀ q, q < R →
    (∀ k, 1 ≤ k → k ≤ q → Integrated A R γ β K k) → Grades A R γ β K q →
    ∀ (st : HState V d) (hs : P.Good st) (H : Finset V),
      Allowed A (band A R γ (q+1)) st H →
    raw (step P) (logCost P H (wordsAt P s t r c) (ordered P s t r c)
      (passing P s t r E c) β q) (st.S.card+1) (start P st hs) ≤ W

/-- The same requirement written with the ℓ-transformed row field (no `ordered` lists). -/
def HlogEll (W : ℝ) : Prop :=
  ∀ q, q < R →
    (∀ k, 1 ≤ k → k ≤ q → Integrated A R γ β K k) → Grades A R γ β K q →
    ∀ (st : HState V d) (hs : P.Good st) (H : Finset V),
      Allowed A (band A R γ (q+1)) st H →
    raw (step P) (fun u => columnCost (passing P s t r E c) β q
      (unionChange (wordsAt P s t r c) (ellRow P H u))) (st.S.card+1) (start P st hs) ≤ W

theorem hlogInput_iff (hd : 2 ≤ d) (W : ℝ) :
    HlogInput A R γ β K W ↔ HlogEll A R γ β K W := by
  have he (H : Finset V) (q : ℕ) :
      logCost P H (wordsAt P s t r c) (ordered P s t r c) (passing P s t r E c) β q =
        fun u => columnCost (passing P s t r E c) β q
          (unionChange (wordsAt P s t r c) (ellRow P H u)) := by
    funext u
    exact logCost_eq P H _ _ hd (ordered_set P c) _ β q u
  constructor
  · intro h q hq hl hg st hs H ha
    rw [← he]; exact h q hq hl hg st hs H ha
  · intro h q hq hl hg st hs H ha
    rw [he]; exact h q hq hl hg st hs H ha

/-- `columns_of_transport` with its `hlog` hypothesis named. -/
theorem columns_of_hlogInput (hd : 2 ≤ d) (hinj : P.PortInj)
    (hγ : 0 ≤ γ) (hβ : 0 < β) (hK : 0 ≤ K)
    {τ δ X C W : ℝ} (hτ : 0 ≤ τ) (hδ : δ ≤ γ+1) (hC : 0 ≤ C)
    (hclock : ∀ x, 4 * τ *
      (∑ y, HardCore.Walk.green G d x y * charge A.w (insert y (G.neighborFinset y))) ≤ 1)
    (hX : ∀ x, (∑ y, HardCore.Walk.green G d x y *
      intensity (wordsAt P s t r c) (passing P s t r E c) y) ≤ X)
    (hsmall : (R : ℝ) * (β^2*K) ≤ 1)
    (htax : ∀ q, q < R → ((cells r : ℝ) * crude (cells r) q β) *
      (2 * (Fintype.card V : ℝ) * Real.exp (-(τ * δ))) ≤ 1)
    (habs : 5*X + C*(d : ℝ)^2*W + 1 ≤ K)
    (hmult : ∀ q, q < R → Grades A R γ β K q →
      ∀ b : HState V d, P.Good b → (∃ y, P.nbr b.x b.inc = some y) →
      ∀ H : Finset V, baseline P s t r c ⊆ H →
        charge A.w (H ∪ (univ \ b.S)) ≤ band A R γ (q+1) + δ →
      ∀ j a, 0 < passing P s t r E c j a → b.x ∉ wordsAt P s t r c j a →
        Mult (passing P s t r E c) β q C
          (factor P H (wordsAt P s t r c) (ordered P s t r c) b j a))
    (hlog : HlogInput A R γ β K W) :
    ColumnStep A R γ β K :=
  columns_of_transport A R γ β K hd hinj hγ hβ hK hτ hδ hC hclock hX hsmall htax habs hmult hlog

/-- The angular (U14) column at the plus lift and `u = δ_∅`, at every admitted start, prior
and grade, under the lower-order induction hypotheses at budget `K`, with bound `K'`.
`ColumnStep A R γ β K` is `AngleColumn A R γ β K K` (`columnStep_iff`). -/
def AngleColumn (K' : ℝ) : Prop :=
  ∀ q, q < R →
    (∀ k, 1 ≤ k → k ≤ q → Integrated A R γ β K k) → Grades A R γ β K q →
    ∀ (st : HState V d) (hs : P.Good st) (H : Finset V),
      Allowed A (band A R γ (q+1)) st H →
      raw (step P) (fun u => columnCost (passing P s t r E c) β q
        (unionChange (wordsAt P s t r c) (physical H u)))
          st.S.card (start P st hs) ≤ K'

theorem columnStep_iff : ColumnStep A R γ β K ↔ AngleColumn A R γ β K K := Iff.rfl

/-- **(U14) ⇒ hlog.** The angular column estimate (the paper's (U14) at the plus lift and
`u = δ_∅`) with bound `K'`, together with the lifted ℓ-secant multiplier bound at every row,
gives the hypothesis `hlog` with `W = C·K'`, at the same grades, starts and priors. -/
theorem hlogInput_of_angleColumn (hd : 2 ≤ d) (hβ : 0 < β) {K' C : ℝ} (hC : 0 ≤ C)
    (hcol : AngleColumn A R γ β K K')
    (hmul : ∀ q, q < R → ∀ H : Finset V, ∀ u : Slot P,
      EllMult P H (wordsAt P s t r c) (passing P s t r E c) β q C u) :
    HlogInput A R γ β K (C * K') := by
  classical
  have hμ : ∀ j a, 0 ≤ passing P s t r E c j a :=
    screenLaw_nonneg (passTest P s t r E c)
      (blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i z => (seedLaw_pos _ _ i z).le))
  intro q hq hl hg st hs H ha
  let F : Slot P → ℝ := fun u => columnCost (passing P s t r E c) β q
    (unionChange (wordsAt P s t r c) (physical H u))
  -- hlog's integrand is the ℓ-column, bounded rowwise by `C` times the angular column.
  have hrow (u : Slot P) : logCost P H (wordsAt P s t r c) (ordered P s t r c)
      (passing P s t r E c) β q u ≤ C * F u := by
    rw [logCost_eq P H _ _ hd (ordered_set P c)]
    exact ellCost_le P H _ hμ hβ u (hmul q hq H u)
  have hdead (u : Slot P) (he : u.val = none) : F u = 0 := by
    have hz : unionChange (wordsAt P s t r c) (physical H u) = 0 := by
      funext j a T x
      simp [unionChange, unionField, physical, he, value]
    simp only [F, hz]
    unfold columnCost
    exact sum_eq_zero fun j _ => sum_eq_zero fun a _ => by
      rw [show energy (passing P s t r E c) (PositiveStack.cuts (cells r) q)
          (plus (weight β) ((0 : External (NomBlocks P s t r)) j a) (spike _)) =
          cost (passing P s t r E c) β q 0 from rfl, cost_zero, mul_zero]
  have hpos (u : Slot P) : 0 ≤ F u :=
    sum_nonneg fun j _ => sum_nonneg fun a _ =>
      mul_nonneg (hμ j a) (cost_nonneg hμ β q _)
  calc raw (step P) (logCost P H (wordsAt P s t r c) (ordered P s t r c)
          (passing P s t r E c) β q) (st.S.card+1) (start P st hs)
        ≤ raw (step P) (fun u => C * F u) (st.S.card+1) (start P st hs) :=
          raw_mono (step P) hrow _ _
    _ = C * raw (step P) F (st.S.card+1) (start P st hs) := raw_const_mul _ C F _ _
    _ ≤ C * raw (step P) F st.S.card (start P st hs) :=
          mul_le_mul_of_nonneg_left (all_depths P hdead hpos _ _) hC
    _ ≤ C * K' := mul_le_mul_of_nonneg_left (hcol q hq hl hg st hs H ha) hC

end Downstream

end CriticalCounting.HardCore.D3
