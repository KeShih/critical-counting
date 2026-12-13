import CriticalCounting.Ising.PortEvents.ToWord
/-!
# Exact polymer sums and the first Ising coefficient

Use a bijection on accepted forward words, not a two-to-one argument on all words.
This permits signed products as well as observables sensitive to the order of non-return
heads. The static blocker test translates to two disjointness tests. Only the unblocked
signed single-cycle case is asserted to compute a power-series coefficient.

Integration notes (review). Scope and status (review). `plan_first` is the identity target(FiniteTape.plan … rank ∅ ∅) = PowerSeries.coeff 1 ((H.expand Δ pf ps).Bser U x). It holds for every weighted multigraph `H` whose edge ends use distinct ports (`hinj`), with `2 ≤ Δ`, `|H.t e| ≤ 1/dR Δ` (used only to build the bounded unary signs) and an injective `rank`. The paper's port expansion is the case `H = ofSimpleGraph G t`, `pf, ps = portFst P, portSnd P`, `hinj = endPort_injective t P`; for `3 ≤ Δ`, `dR Δ = (Δ:ℝ) - 1` matches the `ht` of `TapeBridge.portExpansion_algorithm_eps_of_tapes`. The proof replaces the 'signed half-sum lemma' previously listed as open in `FiniteTape` with an exact bijection (`sum_events`) between `Forward`-accepted oriented words and residual polymers through `x`. That bijection needs no sign or reversal-symmetry assumption, and it needs no simple-graph assumption: 2-cycles of the multigraph expansion are counted on both sides. Coefficient index 1 is TapeBridge's `k = 1`. In `Device/Candidates.coeff_succ_eq_sum_*` it is the index-shifted case `k = 0`: layer 0, no descendants, sign `+1`. Both sides equal `coeff 1`, but no Device theorem is invoked here. `ToWord.admissible` shows that `ordered H pf ps rank` is an admissible `IsOrientation` for those theorems. The plan inherits FiniteTape's deviations from §1.4. It uses one fixed-length atom per length `1..|Ṽ|`, not a uniform length in `3..|Ṽ|`. It decodes all positions, unlike the spine route's stopped first-return path. It uses a rank-based `Forward` test as the canonical direction. Nothing is said about coefficients `k ≥ 2`, so the bias hypothesis of `portExpansion_algorithm_eps_of_tapes`, which concerns every `1 ≤ k ≤ K`, is not discharged. Only its `k = 1` conjunct holds, with zero bias. `estimate_first` bounds the exact-real `TapeBridge.estimate`, which uses an exact Gram oracle and noncomputable representatives, by `3d|Ṽ|²/√M`. It is not a bit, rational, work or runtime bound, and this project has no cost model. In `rawSum`, `g` is arbitrary and is not claimed to factor into local pair factors.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-polymer-sums (sha256 df7c6194...); rechecked here.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Finset
namespace CriticalCounting.Ising.PortEvents.Polymer
open CriticalCounting.Ising.Proposal WeightedMultigraph WalkNorm FiniteTape

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) {c : List (XDart V E Δ)}
local notation "X" => H.expand Δ pf ps

open CriticalCounting.Integration.Tapes Raw TapeBridge

theorem slots_rev (hc : IsOCyc H pf ps U x c) :
    slots H pf ps (revW c) = (slots H pf ps c).reverse := by
  have hr : IsOCyc H pf ps U x (revW c) := hc.reverse
  exact List.append_cancel_right ((IsOCyc.heads_eq H pf ps U hr).symm.trans
    (IsOCyc.heads_revW H pf ps U hc))

variable (rank : XDart V E Δ → ℕ)
  (blockV : Finset (V × Fin Δ)) (blockE : Finset (XEdge V E Δ))

open Classical in
def allowed : Finset (Finset (XEdge V E Δ)) :=
  ((X).polymersThrough x U).filter
    (fun C => Disjoint ((X).support C) blockV ∧ Disjoint C blockE)

theorem allowed_empty : allowed H pf ps U x ∅ ∅ = (X).polymersThrough x U := by
  classical
  ext C
  simp [allowed]

theorem mem_allowed {C : Finset (XEdge V E Δ)} :
    C ∈ allowed H pf ps U x blockV blockE ↔ C ∈ (X).polymersThrough x U ∧
      Disjoint ((X).support C) blockV ∧ Disjoint C blockE := by
  classical
  rw [allowed, mem_filter]

/-- Exact reindexing, without identifying the two slot orders by a symmetry. -/
theorem sum_events (hinj : Function.Injective (H.endPort pf ps))
    (hr : Function.Injective rank)
    (g : Finset (XEdge V E Δ) → List (V × Fin Δ) → ℝ) :
    (∑ c ∈ allWords H pf ps U x rank blockV blockE,
      g (edges c) (slots H pf ps c)) =
    ∑ C ∈ allowed H pf ps U x blockV blockE, g C (ordered H pf ps rank x C) := by
  have hl := expand_isLoopless_of_inj H pf ps hinj
  have hdeg := H.degree_expand_le pf ps hinj
  have ha : ∀ {ds}, ds ∈ allWords H pf ps U x rank blockV blockE →
      Accepted H pf ps U x rank blockV blockE ds :=
    fun {_} hd => (mem_allWords H pf ps U x rank blockV blockE).mp hd
  refine sum_bij (fun c _ => edges c) ?_ ?_ ?_ ?_
  · intro ds hds
    obtain ⟨hc, _, hclear⟩ := ha hds
    exact (mem_allowed H pf ps U x blockV blockE).mpr
      ⟨mem_polymer H pf ps hl hc, (clear_iff H pf ps hc blockV blockE).mp hclear⟩
  · intro ds hd bs hb he
    exact forward_unique H pf ps rank hl (ha hd).1 (ha hb).1 (ha hd).2.1 (ha hb).2.1 he
  · intro C hC
    obtain ⟨hp, hclear⟩ := (mem_allowed H pf ps U x blockV blockE).mp hC
    obtain ⟨hc, hf, he⟩ := chosen_spec H pf ps rank hdeg hl hr hp
    refine ⟨_, (mem_allWords H pf ps U x rank blockV blockE).mpr ⟨hc, hf, ?_⟩, he⟩
    apply (clear_iff H pf ps hc blockV blockE).mpr
    rw [he]
    exact hclear
  · intro ds hd
    rw [ordered_edges H pf ps rank hdeg hl hr (ha hd).1 (ha hd).2.1]

/-- Neither the edge parameters nor the ordered observable need be nonnegative. -/
theorem sum_products (hinj : Function.Injective (H.endPort pf ps))
    (hr : Function.Injective rank) (t : XEdge V E Δ → ℝ)
    (g : Finset (XEdge V E Δ) → List (V × Fin Δ) → ℝ) :
    (∑ c ∈ allWords H pf ps U x rank blockV blockE,
      (c.map (fun f => t f.1)).prod * g (edges c) (slots H pf ps c)) =
    ∑ C ∈ allowed H pf ps U x blockV blockE,
      (∏ e ∈ C, t e) * g C (ordered H pf ps rank x C) := by
  refine Eq.trans ?_ (sum_events H pf ps U x rank blockV blockE hinj hr
    (fun C vs => (∏ e ∈ C, t e) * g C vs))
  refine sum_congr rfl fun ds hds => ?_
  rw [prod_edges H pf ps ((mem_allWords H pf ps U x rank blockV blockE).mp hds).1 t]

theorem envelope_blocked (hinj : Function.Injective (H.endPort pf ps))
    (hr : Function.Injective rank)
    (g : Finset (XEdge V E Δ) → List (V × Fin Δ) → ℝ) :
    (∑ c ∈ allWords H pf ps U x rank blockV blockE,
      wordWeight c * g (edges c) (slots H pf ps c)) =
    ∑ C ∈ allowed H pf ps U x blockV blockE,
      (∏ e ∈ C, wEnv e) * g C (ordered H pf ps rank x C) := by
  have hw : (w : XDart V E Δ → ℝ) = fun f => wEnv f.1 := funext w_eq_wEnv
  simp only [wordWeight, hw]
  exact sum_products H pf ps U x rank blockV blockE hinj hr wEnv g

theorem sum_envelope (hinj : Function.Injective (H.endPort pf ps))
    (hr : Function.Injective rank)
    (g : Finset (XEdge V E Δ) → List (V × Fin Δ) → ℝ) :
    (∑ c ∈ allWords H pf ps U x rank ∅ ∅, wordWeight c * g (edges c) (slots H pf ps c)) =
    ∑ C ∈ (X).polymersThrough x U,
      (∏ e ∈ C, wEnv e) * g C (ordered H pf ps rank x C) := by
  rw [envelope_blocked H pf ps U x rank ∅ ∅ hinj hr g, allowed_empty]

/-- A total readout. Its value on killed paths is immaterial because the checks vanish. -/
def decoded {D : Type*} {N : ℕ} (z : Fin N → Option D) : List D :=
  (List.ofFn z).filterMap id

theorem decoded_encode {D : Type*} {N : ℕ} (y : Fin N → D) :
    decoded (Raw.encode y) = List.ofFn y := by
  have hm : List.ofFn (Raw.encode y) = (List.ofFn y).map some := List.map_ofFn.symm
  rw [decoded, hm, List.filterMap_map]
  exact List.filterMap_some

/-- One unnormalised integral per length. The readout g is not claimed to factor locally. -/
def rawSum (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (g : Finset (XEdge V E Δ) → List (V × Fin Δ) → ℝ) : ℝ :=
  ∑ n ∈ range (Fintype.card (V × Fin Δ)),
    3 * dR Δ * (tape H pf ps U x hΔ hinj n).integral
      (fun z => prodFactors (fun i : Fin ((n+1)*(n+1)+1) =>
        (checks H pf ps U x rank blockV blockE hΔ n i).toFactor) z *
          g (edges (decoded z)) (slots H pf ps (decoded z)))

theorem rawSum_eq (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (hr : Function.Injective rank)
    (g : Finset (XEdge V E Δ) → List (V × Fin Δ) → ℝ) :
    rawSum H pf ps U x rank blockV blockE hΔ hinj g =
    ∑ C ∈ allowed H pf ps U x blockV blockE,
      (∏ e ∈ C, wEnv e) * g C (ordered H pf ps rank x C) := by
  rw [← envelope_blocked H pf ps U x rank blockV blockE hinj hr g,
    ← sum_by_length H pf ps U x rank blockV blockE
      (fun ds => wordWeight ds * g (edges ds) (slots H pf ps ds))]
  unfold rawSum
  refine sum_congr rfl fun n _ => ?_
  exact Raw.integrate H pf ps U x hΔ hinj rank blockV blockE n
    (fun z => g (edges (decoded z)) (slots H pf ps (decoded z)))
    (fun ds => g (edges ds) (slots H pf ps ds)) (fun y => by rw [decoded_encode])

theorem rawSum_unblocked (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (hr : Function.Injective rank)
    (g : Finset (XEdge V E Δ) → List (V × Fin Δ) → ℝ) :
    rawSum H pf ps U x rank ∅ ∅ hΔ hinj g =
    ∑ C ∈ (X).polymersThrough x U,
      (∏ e ∈ C, wEnv e) * g C (ordered H pf ps rank x C) := by
  rw [rawSum_eq H pf ps U x rank ∅ ∅ hΔ hinj hr g, allowed_empty]

theorem plan_polymer (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (ht : ∀ e, |H.t e| ≤ 1 / dR Δ) (hr : Function.Injective rank) :
    target (plan H pf ps U x rank blockV blockE hΔ hinj ht) =
      ∑ C ∈ allowed H pf ps U x blockV blockE, ∏ e ∈ C, (X).t e := by
  rw [plan_target H pf ps U x hΔ hinj ht rank blockV blockE]
  simpa only [mul_one] using
    sum_products H pf ps U x rank blockV blockE hinj hr (X).t (fun _ _ => 1)

/-- The signed first coefficient of the actual (unblocked) residual port graph. -/
theorem plan_first (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (ht : ∀ e, |H.t e| ≤ 1 / dR Δ) (hr : Function.Injective rank) :
    target (plan H pf ps U x rank ∅ ∅ hΔ hinj ht) = PowerSeries.coeff 1 ((X).Bser U x) := by
  rw [plan_polymer H pf ps U x rank ∅ ∅ hΔ hinj ht hr, allowed_empty, (X).coeff_one_Bser]

/-- Exact-real deterministic binary sweep bound, not a bit/runtime or higher-k claim. -/
theorem estimate_first (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (ht : ∀ e, |H.t e| ≤ 1 / dR Δ) (hr : Function.Injective rank)
    (M : ℕ) [NeZero M] :
    |estimate (plan H pf ps U x rank ∅ ∅ hΔ hinj ht) M -
        PowerSeries.coeff 1 ((X).Bser U x)| ≤
      3 * dR Δ * (Fintype.card (V × Fin Δ) : ℝ) ^ 2 / √(M : ℝ) := by
  rw [← plan_first H pf ps U x rank hΔ hinj ht hr]
  exact (estimate_error _ M).trans (div_le_div_of_nonneg_right
    (plan_load H pf ps U x hΔ hinj ht rank ∅ ∅) (Real.sqrt_nonneg _))

end CriticalCounting.Ising.PortEvents.Polymer

