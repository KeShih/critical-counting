import CriticalCounting.HardCore.Forecast.AllStart
import CriticalCounting.HardCore.Forecast.RawPulse
import CriticalCounting.HardCore.Forecast.SlotGeometry

/-!
# A retained order step from ordered pulses

At a score-admitted row, enlarging the fixed erasure prior by the
physical omissions at that row preserves its entire activation field.
Lower orders at this enlarged prior pay the fresh-hit endpoint.  A
test for an actual incoming port is harmless on every row reached
from an admitted restart, not an assumption about arbitrary roots.
The remaining transported quantity is the squared cost of each
ordered log-vacancy sum, not a sum of componentwise energies.

Integration notes (review). Status: a correct conditional reduction. `columns_of_transport` concludes AllStart.ColumnStep A R γ β K, so with `roots_of_columns` it gives Scored.AllRoots. It is not a proof of (U14) and has no cost model.

Glue items this closes:
(1) RawPulse weight-bearing input (i), Trials-B. Inside the order induction, the integrated (I) at orders ≤ q, applied with the tested row itself as root (`row_endpoint`, `prior_field`), gives B = 5 (`endpoint_budget`: top_0 ≤ 4 plus q·β²K ≤ 1). This replaces the m-dependent crude B.
(2) The list input L of raw_column is `ordered`, the trace of the actual emissions (`ordered_set`, from LiftedPulse.trace_set).
(3) The SlotGeometry/ScoreDefs glue. A descendant row u with u.val = some b is Allowed for H ∪ (V∖b.S), physical (H ∪ (V∖b.S)) (start b) = atRow P H u, and testedScore P H A.w δ with δ ≤ γ+1 fits the slack band(k) − band(q+1) ≥ γ+1 for k ≤ q.
(4) The incoming-port guard is harmless (`guarded_missed`).

Remaining hypotheses, none proved here:
- hlog (W). This carries the whole analytic content. By scan_eq the ordered pulse sum telescopes, so logWord(t') = unionChange J (ℓ ∘ physical H t') at the children. The order and multiplicity of `ordered` therefore do not affect any hypothesis or conclusion: any list with toFinset = J gives the same logCost and factor, and the order matters only for a future (U16)–(U23) proof of hlog. hlog is the same-order, same-class column one level deeper, which value_change shows is ColumnStep for the ℓ-field at the children up to multiplier factors. With the C·d² loss it cannot close by iteration. It holds trivially only with a crude W, and the content is W = L^{O(1)}.
- hmult (Trials-C, the lifted sec multiplier, with C independent of m). Its premises give Grades q but not the Integrated hypotheses in scope. Adding them would weaken this assumption at no cost.
- hX (a polynomial Green hit potential; ScoredRoots scope (i)).
- hclock (a Green first-moment bound on A.w(N[y]); not derived from Certificate).
- Parameters. htax and hδ force γ+1 ≥ τ⁻¹ log(2|V|·m·crude), which widens every band and hence the prior class for ColumnStep, hmult and hlog. hsmall (only (R−1)β²K ≤ 1 is used) and habs force β² ≤ 1/(R·K) with K ≥ 5X + C d² W + 1. The paper's condition is αL^{C1/2}(1+log R) ≤ L^{−C2}.

ColumnStep's scope relative to (U14) is unchanged: plus lift, u = δ_∅, one additive weight, and validity beyond the frontiers.

Duplication: HasBack restates Allowed's first conjunct and restart_prior's port, and prior_field overlaps AllStart.remove_omissions.

Provenance: the packet's combined check took SlotGeometry from the hc-slot-geometry Check.lean, and it pinned AllStart at 8600b9dd. The installed SlotGeometry (lint omits) and AllStart (8dd64845, docstring) now differ, so the coordinator's direct rebuild is the receipt of record. The current RawPulse (4eccdbee…) and Slot (c6feede2…) hashes equal the postflight hashes, and the diffs are docstring-only. README needs an E row for this module. Review finding (major, documentation): the hypothesis `hlog` is ColumnStep for the ℓ-transformed field at the children, one level deeper and with a C·d² loss; it carries the whole D.3 transport estimate (U16)–(U23), so this module makes no analytic progress on (U14).

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-pulse-columns (sha256 15339901...; rebuilt directly against the current Slot and RawPulse); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored.AllStart

open Finset Seeds Integration Fourier Chronology ForecastSwap ForecastSwap.LiftedPulse RawRowTrial

section Cost

variable {m : ℕ} {Ω : Fin m → Type*} [∀ j, Fintype (Ω j)]
  {μ : ∀ j, Ω j → ℝ} {β : ℝ}

/-- The endpoint cost is the sum of its grades, with no dimension factor. -/
theorem cost_succ (f : Triangular.Vertex Ω) (q : ℕ) :
    cost μ β (q+1) f = cost μ β q f + PositiveStack.top μ β (q+1) f := by
  let B := (univ : Finset (Fin m)).powersetCard (q+1)
  have hU : PositiveStack.cuts m (q+1) = PositiveStack.cuts m q ∪ B := by
    ext T
    simp only [PositiveStack.cuts, mem_filter, mem_univ, true_and, mem_union,
      B, mem_powersetCard, subset_univ]
    omega
  have hD : Disjoint (PositiveStack.cuts m q) B := by
    refine disjoint_left.mpr fun T hT hB => ?_
    exact (Nat.not_succ_le_self q) ((mem_powersetCard.mp hB).2.ge.trans (mem_filter.mp hT).2)
  unfold cost Triangular.energy Triangular.total
  rw [hU, sum_union hD]
  refine congrArg (_ + ·) (sum_congr rfl fun T hT => ?_)
  simp only [plus_spike, (mem_powersetCard.mp hT).2]

/-- The degree-zero term costs at most four. Only positive grades
spend the induction budget. -/
theorem endpoint_budget (hμ : ∀ j a, 0 ≤ μ j a) (h1 : ∀ j, ∑ a, μ j a = 1)
    (f : Triangular.Vertex Ω) (h0 : ∀ y, 0 ≤ f ∅ y ∧ f ∅ y ≤ 2)
    {q : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ k, 1 ≤ k → k ≤ q → PositiveStack.top μ β k f ≤ β^2*K/(k : ℝ)^2) :
    cost μ β q f ≤ 4 + (q : ℝ) * (β^2*K) := by
  induction q with
  | zero =>
    have hu : PositiveStack.cuts m 0 = {∅} := by
      ext T
      simp [PositiveStack.cuts]
    unfold cost Triangular.energy Triangular.total
    rw [hu, sum_singleton, Nat.cast_zero, zero_mul, add_zero]
    refine (Triangular.pexp_mono hμ (g := fun _ => 4) ?_).trans_eq (pexp_const h1 4)
    intro y
    simp only [plus_spike, card_empty, Triangular.diff_empty, Triangular.weight,
      pow_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, div_one, one_mul]
    exact (pow_le_pow_left₀ (h0 y).1 (h0 y).2 2).trans_eq (by norm_num)
  | succ q ih =>
    have hh : 1 ≤ ((q+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
    have hk := (ha (q+1) (Nat.succ_pos q) le_rfl).trans
      (div_le_self (mul_nonneg (sq_nonneg β) hK) (one_le_pow₀ hh))
    rw [cost_succ]
    refine (add_le_add (ih (fun k h l => ha k h (Nat.le_succ_of_le l))) hk).trans_eq ?_
    rw [Nat.cast_succ, add_mul, one_mul, add_assoc]

end Cost

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)

/-- Terminal slots pass this guard. Nonterminal slots require a genuine
incoming edge. -/
def HasBack (u : Slot P) :=
  ∀ b, u.val = some b → ∃ y, P.nbr b.x b.inc = some y

open scoped Classical in
def guardBack (tested : Slot P → Bool) (u : Slot P) :=
  if HasBack P u then tested u else false

theorem child_back (u : Slot P) (i : Fin d) : HasBack P (step P u i) := by
  intro b h
  change u.val.bind (fun a => P.child a i) = some b at h
  cases hu : u.val with
  | none => rw [hu] at h; cases h
  | some a =>
    rw [hu, Option.bind_some] at h
    exact ⟨a.x, (child_prior P h).1⟩

theorem guarded_missed (tested : Slot P → Bool) (u : Slot P)
    (hu : HasBack P u) (n : ℕ) :
    raw (step P) (missed (guardBack P tested)) n u =
      raw (step P) (missed tested) n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have he (i : Fin d) := ih (step P u i) (child_back P u i)
    rw [raw, raw, show missed (guardBack P tested) u = missed tested u by
      rw [missed, guardBack, if_pos hu, missed]]
    exact congrArg (fun f => missed tested u + AngularLoss.slotAvg f) (funext he)

variable {s : HState V d} {t : ℕ} {r : Fin (PortNumbering.padExp t)}

/-- These are the actual marker-local emissions including earlier
siblings in port order. Duplicate emissions are retained. -/
def ordered (s : HState V d) (t : ℕ) (r : Fin (PortNumbering.padExp t))
    (c : Coarse P s t r) :=
  LiftedPulse.trace P (wordAt t r) (fun j (z : NomBlocks P s t r j) =>
    P.Xs s t (replaceBlock (positions r) (rep P s t r c) j z))

omit [DecidableRel G.Adj] in
theorem ordered_set (c : Coarse P s t r) (j : Fin (cells r)) (a : NomBlocks P s t r j) :
    (ordered P s t r c j a).toFinset = wordsAt P s t r c j a :=
  trace_set P (wordAt t r) (fun i (z : NomBlocks P s t r i) =>
    P.Xs s t (replaceBlock (positions r) (rep P s t r c) i z)) j a

variable {P} {c : Coarse P s t r} {E : Extra P s t r} {v : ℝ}
  (A : Certificate P s t r c E v) (R : ℕ) (γ β K : ℝ)

/-- An already absent vertex is invisible at this row for every activation. -/
theorem prior_field (u : Slot P) {b : HState V d} (hu : u.val = some b)
    (H : Finset V) :
    physical (H ∪ (univ \ b.S)) (start P b (u.property b hu)) = atRow P H u := by
  funext U
  have hs : b.S \ ((H ∪ (univ \ b.S)) ∪ U) = b.S \ (H ∪ U) := by
    ext y
    simp only [mem_sdiff, mem_union, mem_univ]
    tauto
  change value G (lamC d) (some b) ((H ∪ (univ \ b.S)) ∪ U) = value G (lamC d) u.val (H ∪ U)
  rw [hu, value, value, hs]

/-- The raw induction at a lower grade may start at the tested row.
No condition on earlier validity or on the support of the fixed prior
is needed. -/
theorem row_endpoint (hd : 2 ≤ d) (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    (hμ : ∀ j a, 0 ≤ passing P s t r E c j a)
    (h1 : ∀ j, ∑ a, passing P s t r E c j a = 1)
    {q : ℕ} (hq : q < R) (hsmall : (q : ℝ) * (β^2*K) ≤ 1)
    (hl : ∀ k, 1 ≤ k → k ≤ q → Integrated A R γ β K k)
    {H : Finset V} (hbase : baseline P s t r c ⊆ H)
    {u : Slot P} {b : HState V d} (hu : u.val = some b)
    (hin : ∃ y, P.nbr b.x b.inc = some y)
    (hcharge : Scored.charge A.w (H ∪ (univ \ b.S)) ≤ band A R γ (q+1) + (γ+1)) :
    cost (passing P s t r E c) β q
      (RawSpike.unionField (wordsAt P s t r c) (atRow P H u)) ≤ 5 := by
  refine (endpoint_budget hμ h1 _ ?_ hK ?_).trans (by linarith only [hsmall])
  · intro y
    exact row_mem P H hd u ((∅ : Finset (Fin (cells r))).biUnion fun j => wordsAt P s t r c j (y j))
  · intro k hk hkq
    have hΔ : (((R - (q+1) : ℕ) : ℝ) + 1) ≤ ((R - k : ℕ) : ℝ) := by
      exact_mod_cast (show R - (q+1) + 1 ≤ R - k by omega)
    have hAllow : Allowed A (band A R γ k) b (H ∪ (univ \ b.S)) := by
      refine ⟨hin, Subset.trans hbase subset_union_left, subset_union_right, hcharge.trans ?_⟩
      unfold band reserve
      linarith only [hΔ, mul_le_mul_of_nonneg_left hΔ hγ]
    have h := hl k hk hkq b (u.property b hu) _ hAllow 1
    rw [← prior_field u hu H]
    refine root_bound (step P) ?_ 0 (start P b (u.property b hu)) h
    intro w
    exact sum_nonneg fun _ _ => sum_nonneg fun x _ =>
      mul_nonneg (pmass_nonneg hμ x) (sq_nonneg _)

/-- The physical column reduction at one q and one restart. The tested
rows need only fit the charge allowance and the smooth multiplier bound;
their endpoint budgets are not separate hypotheses. -/
theorem row_column (hd : 2 ≤ d) (hγ : 0 ≤ γ) (hβ : 0 < β) (hK : 0 ≤ K)
    (hμ : ∀ j a, 0 ≤ passing P s t r E c j a)
    (h1 : ∀ j, ∑ a, passing P s t r E c j a = 1)
    {q : ℕ} (hq : q < R) (hsmall : (q : ℝ) * (β^2*K) ≤ 1)
    (hl : ∀ k, 1 ≤ k → k ≤ q → Integrated A R γ β K k)
    {st : HState V d} (hs : P.Good st) {H : Finset V}
    (hprior : Allowed A (band A R γ (q+1)) st H)
    (tested : Slot P → Bool) {C X W ε : ℝ} (hC : 0 ≤ C)
    (htest : ∀ u : Slot P, tested u = true → ∀ b, u.val = some b →
      Scored.charge A.w (H ∪ (univ \ b.S)) ≤ band A R γ (q+1) + (γ+1))
    (hmult : ∀ u : Slot P, tested u = true → ∀ b, u.val = some b →
      (∃ y, P.nbr b.x b.inc = some y) →
      ∀ j a, 0 < passing P s t r E c j a → b.x ∉ wordsAt P s t r c j a →
        Mult (passing P s t r E c) β q C
          (factor P H (wordsAt P s t r c) (ordered P s t r c) b j a))
    (hx : raw (step P) (hitMass P (wordsAt P s t r c) (passing P s t r E c))
      st.S.card (start P st hs) ≤ X)
    (hw : raw (step P) (logCost P H (wordsAt P s t r c) (ordered P s t r c)
      (passing P s t r E c) β q) (st.S.card+1) (start P st hs) ≤ W)
    (he : raw (step P) (missed tested) st.S.card (start P st hs) ≤ ε) :
    raw (step P) (fun u => RawSpike.columnCost (passing P s t r E c) β q
        (RawSpike.unionChange (wordsAt P s t r c) (physical H u)))
      st.S.card (start P st hs) ≤
      5*X + C*(d : ℝ)^2*W + ((cells r : ℝ) * crude (cells r) q β) * ε := by
  have ht : Trials P H (wordsAt P s t r c) (ordered P s t r c)
      (passing P s t r E c) β q 5 C (guardBack P tested) := by
    intro u h b hb
    have hback : HasBack P u := by
      by_contra hn
      rw [guardBack, if_neg hn] at h
      cases h
    rw [guardBack, if_pos hback] at h
    exact ⟨row_endpoint A R γ β K hd hγ hK hμ h1 hq hsmall hl hprior.2.1
      hb (hback b hb) (htest u h b hb), hmult u h b hb (hback b hb)⟩
  have hstart : HasBack P (start P st hs) := by
    intro b hb
    change some st = some b at hb
    cases hb
    exact hprior.1
  rw [← guarded_missed P tested (start P st hs) hstart] at he
  exact raw_column P H (wordsAt P s t r c) (ordered P s t r c) hd hμ h1
    (ordered_set P c) hβ (by norm_num : (0 : ℝ) ≤ 5) hC ht st.S.card (start P st hs) hx hw he

open HardCore.Walk (green)

/-- Closing the raw induction step using the actual ordered words.
X is a uniform Green potential; the rejected-row tax uses |V| only to
upper bound the actual horizon. C is a squared multiplier bound and W
is a bound on the transported ordered-log column, with the extra child
layer. Both may use only grades through q, never q+1. -/
theorem columns_of_transport (hd : 2 ≤ d) (hinj : P.PortInj)
    (hγ : 0 ≤ γ) (hβ : 0 < β) (hK : 0 ≤ K)
    {τ δ X C W : ℝ} (hτ : 0 ≤ τ) (hδ : δ ≤ γ+1) (hC : 0 ≤ C)
    (hclock : ∀ x, 4 * τ *
      (∑ y, green G d x y * Scored.charge A.w (insert y (G.neighborFinset y))) ≤ 1)
    (hX : ∀ x, (∑ y, green G d x y *
      intensity (wordsAt P s t r c) (passing P s t r E c) y) ≤ X)
    (hsmall : (R : ℝ) * (β^2*K) ≤ 1)
    (htax : ∀ q, q < R → ((cells r : ℝ) * crude (cells r) q β) *
      (2 * (Fintype.card V : ℝ) * Real.exp (-(τ * δ))) ≤ 1)
    (habs : 5*X + C*(d : ℝ)^2*W + 1 ≤ K)
    (hmult : ∀ q, q < R → Grades A R γ β K q →
      ∀ b : HState V d, P.Good b → (∃ y, P.nbr b.x b.inc = some y) →
      ∀ H : Finset V, baseline P s t r c ⊆ H →
        Scored.charge A.w (H ∪ (univ \ b.S)) ≤ band A R γ (q+1) + δ →
      ∀ j a, 0 < passing P s t r E c j a → b.x ∉ wordsAt P s t r c j a →
        Mult (passing P s t r E c) β q C
          (factor P H (wordsAt P s t r c) (ordered P s t r c) b j a))
    (hlog : ∀ q, q < R →
      (∀ k, 1 ≤ k → k ≤ q → Integrated A R γ β K k) → Grades A R γ β K q →
      ∀ (st : HState V d) (hs : P.Good st) (H : Finset V),
        Allowed A (band A R γ (q+1)) st H →
      raw (step P) (logCost P H (wordsAt P s t r c) (ordered P s t r c)
        (passing P s t r E c) β q) (st.S.card+1) (start P st hs) ≤ W) :
    ColumnStep A R γ β K := by
  classical
  have hμ : ∀ j a, 0 ≤ passing P s t r E c j a :=
    screenLaw_nonneg (passTest P s t r E c)
      (blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i z => (seedLaw_pos _ _ i z).le))
  have h1 : ∀ j, ∑ a, passing P s t r E c j a = 1 :=
    screenLaw_sum (passTest P s t r E c)
      (sum_blockLaw (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i => sum_seedLaw _ _ i))
  intro q hq hl hg st hs H ha
  have hsize : (q : ℝ) * (β^2*K) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq.le)
      (mul_nonneg (sq_nonneg _) hK)).trans hsmall
  have ht (u : Slot P) (hu : testedScore P H A.w δ u = true)
      (b : HState V d) (hb : u.val = some b) :
      Scored.charge A.w (H ∪ (univ \ b.S)) ≤ band A R γ (q+1) + δ := by
    have he : priorScore P H A.w u ≤ Scored.charge A.w H + δ := of_decide_eq_true hu
    rw [priorScore, hb] at he
    exact he.trans (add_le_add ha.2.2.2 le_rfl)
  have hx := (raw_hit P hinj (wordsAt P s t r c) hμ st.S.card st hs).trans (hX st.x)
  have he := raw_missed P H A.w hd hinj A.nonneg st hs ha.2.2.1 hτ hclock δ st.S.card
  have he' := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ st.S)) (by norm_num : (0 : ℝ) ≤ 2))
    (Real.exp_pos _).le)
  refine (row_column A R γ β K hd hγ hβ hK hμ h1 hq hsize hl hs ha
    (testedScore P H A.w δ) hC ?_ ?_ hx (hlog q hq hl hg st hs H ha) he').trans
    ((add_le_add le_rfl (htax q hq)).trans habs)
  · exact fun u hu b hb => (ht u hu b hb).trans (add_le_add le_rfl hδ)
  · exact fun u hu b hb hi => hmult q hq hg b (u.property b hb) hi H ha.2.1 (ht u hu b hb)

end CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored.AllStart
