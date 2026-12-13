import CriticalCounting.HardCore.Forecast.ScoredRoots
import CriticalCounting.HardCore.Forecast.RawSpike
import CriticalCounting.HardCore.Forecast.LiftedPulse
import CriticalCounting.HardCore.Forecast.Slot

/-!
# The retained-tree order induction

The static tree is fixed before the deterministic prior H and all fresh
and latent draws.  Even if H erases a pivot its descendants are retained.
Only the physical unperturbed slot operation can end a branch.

A step at grade q of a lifted column may use raw integrated derivative
estimates only through order q.  Its conclusion supplies order q+1.
The finite induction, prefix horizon, frozen-word conversion, extraction
of the restarted root, and shrinking of the final scale are proved here.
The uniform bound for the physical column itself is an explicit input.

Integration notes (review). Status: a conditional order induction (I) of Appendix E on the retained physical slot tree, ending in Scored.AllRoots. It is not a forecast estimate. `roots_of_columns` proves ColumnStep A D.R γ β K ⇒ AllRoots D A (D.α²K) for γ, K ≥ 0 and 0 < D.α ≤ β. This closes the link 'AllRoots, hence RootCap off bad via Scored.roots_of_score, from a column bound' that the README E rows and the RawSpike/ScoredRoots notes record open. The pieces are the strong induction on the order (`integrated_of_columns`, using `RawSpike.raw_top` and `compatible_union`); the stack hypothesis by freezing (`lower_grades`, `freeze_diff`, `budget_freeze`, frozen cost ≤ |T| by `active_cost`); horizon truncation at |st.S| (`truncate`, `all_depths`); removal of the root omissions (`remove_omissions`); and readout shrinking β → D.α (`shrink_top`). Budgets: band(k) = reserve(R,k) + γ(R−k) decreases by γ+1 per order. γ+1 is the paper's comparison-start allowance (C*+3)S0 in certificate units, and the paper's U_q corresponds to band(q). ColumnStep, the sole analytic input, is the raw empty-spike column bound: Σ_p d^{-|p|} columnCost_q(unionChange) ≤ K at every Good st with a predecessor and every prior H with baseline ∪ (univ∖st.S) ⊆ H and charge_w(H) ≤ band(q+1). The bound must hold with the integrated (I) at orders ≤ q and the frozen grades as the only hypotheses, and with the base case q=0 unconditional. It is the paper's (U14) only at the plus lift and u = δ_∅. Its admissible class is cut out by one additive weight, not by the paper's premises of (U14): word geometry, Gs̄ ≤ p, polynomial G-profiles of each retained prior and word, (U13), the (A1) two-sign subtree trial, and (H1)–(H2). It must also hold beyond the score frontiers. It may therefore be stronger than what D.3 proves; see ScoredRoots scope limit (i), which needs a family of weights. Calling it the 'uniform physical column' should mean exactly this. ColumnStep holds trivially with a crude K, which forces α tiny and a non-polylog degree. The content is K = L^{O(1)} for all graphs, roots, tags and levels. Not stated: the composite 'ColumnStep for each positive tag ⇒ LevelInput' (substitute into `level_of_scored`), RootPrograms, and ForecastTheorem. Duplication: `none_raw` generalizes SlotPath.collect_dead. `physical` uses LiftedPulse.value, which duplicates PhysicalRoots.kill and Scored.probe_eq_hc. The Grades premise of ColumnStep is redundant, since `lower_grades` derives it. Still open: ColumnStep itself (D.3: (U13), (U15)–(U19), the prefix-density telescope, (H1)–(H2), with remote tails), the certificate and screen construction with its discards, the family-of-weights version, and the parameters. There is no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-all-start (sha256 8600b9dd...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored.AllStart

open Finset Seeds Integration Fourier Chronology ForecastSwap ForecastSwap.LiftedPulse RawRowTrial

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)

section Horizon

/-- The horizon counts the root as its first row. -/
def height (t : Slot P) : ℕ := t.val.elim 0 (fun st => st.S.card)

theorem none_raw {f : Slot P → ℝ} (hf : ∀ t, t.val = none → f t = 0)
    (t : Slot P) (ht : t.val = none) (n : ℕ) : raw (step P) f n t = 0 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have h0 (i : Fin d) : raw (step P) f n (step P t i) = 0 := by
      apply ih
      change t.val.bind (fun st => P.child st i) = none
      simp only [ht, Option.bind_none]
    rw [raw, hf t ht]
    simp only [AngularLoss.slotAvg, h0, sum_const_zero, zero_div, add_zero]

theorem truncate {f : Slot P → ℝ} (hf : ∀ t, t.val = none → f t = 0)
    (t : Slot P) (n : ℕ) (h : height P t ≤ n) :
    raw (step P) f (n+1) t = raw (step P) f n t := by
  induction n generalizing t with
  | zero =>
    cases ht : t.val with
    | none => exact (none_raw P hf t ht _).trans (none_raw P hf t ht _).symm
    | some st =>
      have ht' : 0 < st.S.card := card_pos.mpr ⟨_, (t.property st ht).1⟩
      rw [height, ht] at h
      exact False.elim ((not_le.mpr ht') h)
  | succ n ih =>
    cases ht : t.val with
    | none => exact (none_raw P hf t ht _).trans (none_raw P hf t ht _).symm
    | some st =>
      have hh : st.S.card ≤ n+1 := by rw [height, ht] at h; exact h
      change f t + AngularLoss.slotAvg (fun i => raw (step P) f (n+1) (step P t i)) =
        f t + AngularLoss.slotAvg (fun i => raw (step P) f n (step P t i))
      refine congrArg (fun u : Fin d → ℝ => f t + AngularLoss.slotAvg u) (funext fun i => ?_)
      apply ih
      change (t.val.bind fun a => P.child a i).elim 0 (fun u => u.S.card) ≤ n
      rw [ht, Option.bind_some]
      cases hc : P.child st i with
      | none => exact Nat.zero_le _
      | some u => exact Nat.le_of_lt_succ ((P.child_card_lt (t.property st ht) hc).trans_le hh)

theorem all_depths {f : Slot P → ℝ} (hf : ∀ t, t.val = none → f t = 0)
    (hp : ∀ t, 0 ≤ f t) (t : Slot P) (n : ℕ) :
    raw (step P) f n t ≤ raw (step P) f (height P t) t := by
  induction n with
  | zero => exact raw_nonneg (step P) hp _ _
  | succ n ih =>
    rcases le_or_gt (height P t) n with h | h
    · rw [truncate P hf t n h]; exact ih
    · have hm : Monotone (fun k => raw (step P) f k t) :=
        monotone_nat_of_le_succ (fun k => raw_step (step P) hp k t)
      exact hm h

end Horizon

section Scaling

variable {m : ℕ} {Ω : Fin m → Type*} [∀ j, Fintype (Ω j)]

/-- Shrinking α at final readout never calls the physical induction
again, and in particular does not alter the screened product. -/
theorem shrink_top (μ : ∀ j, Ω j → ℝ) (Y : Triangular.Vertex Ω)
    {α β K : ℝ} (ha : 0 < α) (hb : α ≤ β) (hK : 0 ≤ K)
    {k : ℕ} (hk : 1 ≤ k) (h : PositiveStack.top μ β k Y ≤ β^2 * K) :
    PositiveStack.top μ α k Y ≤ α^2 * K := by
  let u := α / β
  have hp := ha.trans_le hb
  have hu : 0 ≤ u := div_nonneg ha.le hp.le
  have hs : u ≤ 1 := (div_le_one hp).mpr hb
  have he : u * β = α := div_mul_cancel₀ _ hp.ne'
  have hw : Triangular.weight α k = u^k * Triangular.weight β k := by
    unfold Triangular.weight
    rw [← mul_div_assoc, ← mul_pow, he]
  calc
    _ = (u^k)^2 * PositiveStack.top μ β k Y := by
      unfold PositiveStack.top
      rw [mul_sum]
      refine sum_congr rfl fun Q _ => ?_
      rw [← Triangular.pexp_const_mul]
      refine congrArg (pexp μ) (funext fun y => ?_)
      simp only [hw, mul_assoc, mul_pow]
    _ ≤ (u^k)^2 * (β^2*K) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ u^2 * (β^2*K) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hu k)
        (pow_le_of_le_one hu hs (by omega)) 2) (mul_nonneg (sq_nonneg _) hK)
    _ = _ := by rw [← mul_assoc, ← mul_pow, he]

end Scaling

variable {P}

/-- The extra prior does not occur in the child map or the root state. -/
def physical (H : Finset V) (u : Slot P) (U : Finset V) : ℝ :=
  value G (lamC d) u.val (H ∪ U)

section Freeze

variable {m : ℕ} {Ω : Fin m → Type*} (J : ∀ i, Ω i → Finset V)

def held (H : Finset V) (T : Finset (Fin m)) (z : Vec Ω) :=
  H ∪ T.biUnion fun j => J j (z j)

theorem freeze_diff (H : Finset V) (u : Slot P) (T : Finset (Fin m)) (z : Vec Ω)
    (B : Finset (Fin m)) (y : Vec Ω) :
    Triangular.diff (RawSpike.unionField J (physical H u))
        (B \ T) T (Triangular.keep T z y) =
      1 * Triangular.diff (RawSpike.unionField J (physical (held J H T z) u))
        (B \ T) ∅ y := by
  rw [one_mul]
  refine sum_congr rfl fun I hI => ?_
  have hi := mem_powerset.mp hI
  have ht : T.biUnion (fun j => J j (Triangular.keep T z y j)) =
      T.biUnion (fun j => J j (z j)) :=
    biUnion_congr rfl (fun j hj => congrArg (J j) (if_pos hj))
  have hu : I.biUnion (fun j => J j (Triangular.keep T z y j)) =
      I.biUnion (fun j => J j (y j)) :=
    biUnion_congr rfl (fun j hj => congrArg (J j) (if_neg (mem_sdiff.mp (hi hj)).2))
  simp only [RawSpike.unionField, physical, held, empty_union, union_biUnion, ht, hu, union_assoc]

end Freeze

variable {s : HState V d} {t : ℕ} {r : Fin (PortNumbering.padExp t)}
  {c : Coarse P s t r} {E : Extra P s t r} {v : ℝ}
  (A : Certificate P s t r c E v) (R : ℕ) (γ β K : ℝ)

/-- The score band pays 1 for each frozen activation and γ+1 for a
chart's fixed additions. Normalized units are those of the certificate. -/
def band (k : ℕ) : ℝ := reserve A R k + γ * ((R - k : ℕ) : ℝ)

def Allowed (M : ℝ) (st : HState V d) (H : Finset V) : Prop :=
  (∃ y, P.nbr st.x st.inc = some y) ∧ baseline P s t r c ⊆ H ∧
  (univ \ st.S) ⊆ H ∧ charge A.w H ≤ M

/-- No disjointness or legality assumption on H is needed. -/
theorem budget_freeze (hγ : 0 ≤ γ)
    (hμ : ∀ j a, 0 ≤ passing P s t r E c j a)
    {q k : ℕ} {st : HState V d} {H : Finset V}
    (ha : Allowed A (band A R γ (q+1) + (γ+1)) st H)
    {T : Finset (Fin (cells r))} {z : Words P s t r} (hq : q < R)
    (hk : k + T.card ≤ q) (hz : 0 < pmass (passing P s t r E c) z) :
    Allowed A (band A R γ k) st (held (wordsAt P s t r c) H T z) := by
  obtain ⟨hin,hb,hs,hH⟩ := ha
  refine ⟨hin, Subset.trans hb subset_union_left, Subset.trans hs subset_union_left, ?_⟩
  refine (charge_union A.nonneg _ _).trans ((add_le_add hH (active_cost A hμ hz T)).trans ?_)
  have hs₁ : ((R - (q + 1) : ℕ) : ℝ) + 1 + T.card ≤ ((R - k : ℕ) : ℝ) := by
    exact_mod_cast (show R - (q + 1) + 1 + T.card ≤ R - k by omega)
  have hs₂ : ((R - (q + 1) : ℕ) : ℝ) + 1 ≤ ((R - k : ℕ) : ℝ) :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hs₁
  unfold band reserve
  linarith only [hs₁, mul_le_mul_of_nonneg_left hs₂ hγ]

/-- Full order-k integrated derivative, on every admitted static tree
and every horizon. This is stronger than the final empty-prefix bound. -/
def Integrated (k : ℕ) : Prop :=
  ∀ (st : HState V d) (hs : P.Good st) (H : Finset V),
    Allowed A (band A R γ k) st H →
      ∀ n, raw (step P) (fun u => PositiveStack.top (passing P s t r E c) β k
        (RawSpike.unionField (wordsAt P s t r c) (physical H u))) n (start P st hs) ≤
          β^2 * K / (k : ℝ)^2

/-- Actual frozen grade stacks at any lower order. Here the same n and
the same static tree are used after the prior is enlarged. -/
def Grades (q : ℕ) : Prop :=
  ∀ (st : HState V d) (hs : P.Good st) (H : Finset V),
    Allowed A (band A R γ (q+1) + (γ+1)) st H →
    ∀ (T : Finset (Fin (cells r))) (z : Words P s t r), 0 < pmass (passing P s t r E c) z →
    ∀ k, 1 ≤ k → k + T.card ≤ q →
    ∀ n, raw (step P) (fun u =>
      Triangular.gradeCost (passing P s t r E c) (PositiveStack.cuts (cells r) q) β
        (RawSpike.unionField (wordsAt P s t r c) (physical H u)) T z k) n (start P st hs) ≤
        β^2 * K / (k : ℝ)^2

theorem lower_grades (hγ : 0 ≤ γ) (hμ : ∀ j a, 0 ≤ passing P s t r E c j a)
    {q : ℕ} (hq : q < R)
    (hl : ∀ k, 1 ≤ k → k ≤ q → Integrated A R γ β K k) :
    Grades A R γ β K q := by
  intro st hs H ha T z hz k hk hkt n
  have ha' := budget_freeze A R γ hγ hμ ha hq hkt hz
  have hi := hl k hk (by omega) st hs _ ha' n
  refine le_trans (raw_mono (step P) (fun u => ?_) n (start P st hs)) hi
  have he := grade_top hμ β 1 q k _ _ T z (freeze_diff (wordsAt P s t r c) H u T z)
  simpa only [one_pow, one_mul] using he

/-- The remaining analytic step. Its grade q column, tested at the plus
empty spike, may use integrated estimates only at orders 1 through q.
At q=0 both lower-order hypotheses are vacuous; the column bound is not. -/
def ColumnStep : Prop :=
  ∀ q, q < R →
    (∀ k, 1 ≤ k → k ≤ q → Integrated A R γ β K k) →
    Grades A R γ β K q →
    ∀ (st : HState V d) (hs : P.Good st) (H : Finset V),
      Allowed A (band A R γ (q+1)) st H →
      raw (step P) (fun u => RawSpike.columnCost (passing P s t r E c) β q
        (RawSpike.unionChange (wordsAt P s t r c) (physical H u)))
          st.S.card (start P st hs) ≤ K

theorem integrated_of_columns (hγ : 0 ≤ γ)
    (hμ : ∀ j a, 0 ≤ passing P s t r E c j a)
    (h1 : ∀ j, ∑ a, passing P s t r E c j a = 1)
    (hcol : ColumnStep A R γ β K) (k : ℕ) :
    1 ≤ k → k ≤ R → Integrated A R γ β K k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hR
    cases k with
    | zero => omega
    | succ q =>
      intro st hs H ha n
      have hl (l : ℕ) (hp : 1 ≤ l) (hu : l ≤ q) : Integrated A R γ β K l :=
        ih l (by omega) hp (by omega)
      have hc := hcol q hR hl (lower_grades A R γ β K hγ hμ hR hl) st hs H ha
      let J := wordsAt P s t r c
      let μ := passing P s t r E c
      let F := fun u : Slot P => PositiveStack.top μ β (q+1)
        (RawSpike.unionField J (physical H u))
      have hn (u : Slot P) (he : u.val = none) : F u = 0 := by
        simp [F, PositiveStack.top, pexp, Triangular.diff, RawSpike.unionField, physical, he, value]
      have hp (u : Slot P) : 0 ≤ F u :=
        sum_nonneg fun _ _ => sum_nonneg fun y _ =>
          mul_nonneg (pmass_nonneg hμ y) (sq_nonneg _)
      have hm := RawSpike.raw_top (step P) hμ h1
        (fun u => RawSpike.compatible_union μ J (physical H u)) hc
      refine (all_depths P hn hp (start P st hs) n).trans ?_
      rw [Nat.cast_succ]
      exact hm

/-- The nominal incoming predecessor is already erased. At final
readout one may take precisely the state's own omitted set for H. -/
theorem remove_omissions (st : HState V d) (hs : P.Good st) :
    RawSpike.unionField (wordsAt P s t r c) (physical (univ \ st.S) (start P st hs)) =
      fun I y => hcAngle G (lamC d)
        (st.S \ I.biUnion (fun j => wordsAt P s t r c j (y j))) st.x := by
  funext I y
  let U := I.biUnion (fun j => wordsAt P s t r c j (y j))
  change hcAngle G (lamC d) (st.S \ ((univ \ st.S) ∪ U)) st.x = hcAngle G (lamC d) (st.S \ U) st.x
  have hh : st.S \ ((univ \ st.S) ∪ U) = st.S \ U := by
    ext y
    simp only [mem_sdiff, mem_union, mem_univ]
    tauto
  rw [hh]

/-- Switch from the order-induction amplitude β to any smaller positive
readout amplitude D.α. No prior is strengthened and no mass is reweighted. -/
theorem roots_of_columns (D : Order) (hγ : 0 ≤ γ) (hK : 0 ≤ K) (ha : D.α ≤ β)
    (hcol : ColumnStep A D.R γ β K) :
    AllRoots D A (D.α^2 * K) := by
  classical
  have hμ : ∀ j a, 0 ≤ passing P s t r E c j a :=
    screenLaw_nonneg (passTest P s t r E c)
      (blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i z => (seedLaw_pos _ _ i z).le))
  have h1 : ∀ j, ∑ a, passing P s t r E c j a = 1 :=
    screenLaw_sum (passTest P s t r E c)
      (sum_blockLaw (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i => sum_seedLaw _ _ i))
  intro k hk hR st hs hi hb hx
  have hscope : Allowed A (band A D.R γ k) st (univ \ st.S) :=
    ⟨hi,hb,Subset.refl _,hx.trans (le_add_of_nonneg_right
      (mul_nonneg hγ (Nat.cast_nonneg _)))⟩
  have hm := integrated_of_columns A D.R γ β K hγ hμ h1 hcol k hk hR st hs _ hscope 1
  have hp (u : Slot P) : 0 ≤ PositiveStack.top (passing P s t r E c) β k
      (RawSpike.unionField (wordsAt P s t r c) (physical (univ \ st.S) u)) :=
    sum_nonneg fun _ _ => sum_nonneg fun y _ => mul_nonneg (pmass_nonneg hμ y) (sq_nonneg _)
  have hroot := root_bound (step P) hp 0 (start P st hs) hm
  rw [remove_omissions] at hroot
  apply shrink_top _ _ D.hα ha hK hk
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  exact hroot.trans (div_le_self (mul_nonneg (sq_nonneg _) hK) (one_le_pow₀ hk'))

end CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored.AllStart
