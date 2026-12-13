import CriticalCounting.Ising.PortEvents
import Mathlib.Algebra.BigOperators.Fin

/-!
# Raw killed path and exact fixed-length integral (Ising §1.4)

The carrier is Option XDart, not Option of a batch-augmented local state.
Thus each clean word has a unique raw tape. The mass identity below is
not a multiplicity claim for arbitrary augmented readers or polymers.

Integration notes (review). Main results and scope. `tape H pf ps U x hΔ hinj n` is the paper's raw killed Markov tape (§1.4, 'run the raw Markov tape') on N = n+1 sites. The loose-root first row is `rootLaw` (w h/3), later rows are `proposal`, and leftover mass goes to an absorbing kill letter. `tape_law` identifies its law on clean tapes with `rootWordProb`. `checks` lists N²+1 nonnegative pair factors: one unary endpoint acceptance 1/(d h(last)) and N² tests for presence, return to x, links, simple heads, the closing link, the rank direction f₁ < rev f_N, and static blocks. Their product is 1[accepted]·1/(d h(last)) (`checks_exact`). `integrate` is the exact change of measure 3d·E_raw[checks·F] = Σ_{c ∈ wordsAt n} w(c) g(c) for every F with F∘encode = g∘ofFn, with no division by acceptance mass. `integrate_signed` recovers Σ_c ∏ t_e (bounded unary factors t/w under the edge promise, `signed_bound`). The identity holds for an arbitrary `rank`. That each unoriented cycle is counted exactly once needs an injective rank (`PortEvents.orientOK_forward`). For a simple graph's port expansion, wordsAt n is empty for n ≤ 1. For multigraphs with loops on adjacent ports, two-dart cycles appear at n = 1, as in `WalkNorm.OCyc`. Not covered here:
- the uniform length choice or summation over n, and the stopped first-return variant of the referee spine route;
- child batches, rounded child masses, logarithmic counters, the cap, and the 2^(counter−B) restoration;
- ancestor masks across tapes;
- any identification of Σ_n Σ_{wordsAt n} w(c) with `Device.Retained.compHat`/`exactMass` (this needs the open polymer↔oriented-word bridge);
- Tape 2 and the retained law actually sampled.

This module therefore gives the leaf-component, fixed-length part of 'explicit tape of one component', and closes no Device interface by itself.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-port-raw (sha256 722e3482...); rechecked here.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Finset
open CriticalCounting.Integration.Tapes

namespace CriticalCounting.Ising.PortEvents.Raw

open CriticalCounting.Ising.Proposal WeightedMultigraph WalkNorm

variable {V E D : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ n N : ℕ}

/-- No incoming parent at index zero; the previous index at each successor. -/
def linePar (i : Fin (n + 1)) : Option (Fin (n + 1)) :=
  Fin.cases (motive := fun _ => Option (Fin (n + 1))) none (fun j => some j.castSucc) i

theorem linePar_lt (v p : Fin (n + 1)) (hvp : linePar v = some p) : p < v := by
  revert hvp
  refine Fin.cases ?_ (fun j => ?_) v
  · simp [linePar]
  · intro h
    have eq : j.castSucc = p := by simpa [linePar] using h
    rw [← eq]
    exact j.castSucc_lt_succ

/-- The only embedding used for raw clean words. -/
def encode (y : Fin N → D) : Fin N → Option D := fun i => some (y i)

theorem encode_injective : Function.Injective (encode (N := N) (D := D)) :=
  fun _ _ he => funext fun i => Option.some.inj (congrFun he i)

theorem index_unique {c : List D} (hl : c.length = N) :
    ∃! y : Fin N → D, List.ofFn y = c := by
  refine ⟨fun i => c.get (Fin.cast hl.symm i), ?_, ?_⟩
  · exact (List.ofFn_congr hl c.get).symm.trans (List.ofFn_get c)
  · intro y hy
    apply List.ofFn_injective
    exact hy.trans ((List.ofFn_get c).symm.trans (List.ofFn_congr hl c.get))

variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))

local notation "Dart" => XDart V E Δ
local notation "Letter" => Option (XDart V E Δ)

/-- Outer none means no parent, inner none means killed: the two must differ. -/
def live : Option Letter → Dart → ℝ
  | none => rootLaw H pf ps U x
  | some none => fun _ => 0
  | some (some e) => proposal H pf ps U e

def row (p : Option Letter) : Letter → ℝ
  | some f => live H pf ps U x p f
  | none => 1 - ∑ f, live H pf ps U x p f

include hΔ hinj in
theorem row_nonneg (p : Option Letter) (a : Letter) : 0 ≤ row H pf ps U x p a := by
  cases a with
  | none =>
    rw [row]
    apply sub_nonneg.mpr
    rcases p with _ | (_ | e)
    · exact rootLaw_sum_le H pf ps hΔ hinj U x
    · simp [live]
    · exact row_sum_le H pf ps hΔ hinj U e
  | some f =>
    rcases p with _ | (_ | e)
    · exact rootLaw_nonneg H pf ps hΔ U x f
    · exact le_rfl
    · exact proposal_nonneg H pf ps hΔ U e f

theorem row_sum (p : Option Letter) : ∑ a, row H pf ps U x p a = 1 := by
  rw [Fintype.sum_option]
  simp only [row]
  ring

/-- A genuine Markov chain on the common killed-dart alphabet. -/
def tape (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps)) (n : ℕ) :
    MarkovForest (n + 1) Letter where
  par := linePar
  par_lt := linePar_lt
  κ _ := row H pf ps U x
  κ_nonneg _ := row_nonneg H pf ps U x hΔ hinj
  κ_sum _ := row_sum H pf ps U x

theorem transitions (y : Fin (n + 1) → Dart) :
    wordProb H pf ps U (y 0) (List.ofFn fun i : Fin n => y i.succ) =
      ∏ i : Fin n, proposal H pf ps U (y i.castSucc) (y i.succ) := by
  induction n with
  | zero => simp [wordProb]
  | succ n ih =>
    rw [List.ofFn_succ, wordProb, Fin.prod_univ_succ]
    exact congrArg (fun z => proposal H pf ps U (y 0) (y (Fin.succ 0)) * z)
      (ih fun i => y i.succ)

theorem tape_law (y : Fin (n + 1) → Dart) :
    (tape H pf ps U x hΔ hinj n).law (encode y) = rootWordProb H pf ps U x (List.ofFn y) := by
  rw [MarkovForest.law, Fin.prod_univ_succ, List.ofFn_succ, rootWordProb, transitions]
  simp only [MarkovForest.pst, tape, linePar, Fin.cases_zero, Fin.cases_succ,
    Option.map_none, Option.map_some, encode, row, live]

variable (rank : XDart V E Δ → ℕ)
  (blockV : Finset (V × Fin Δ)) (blockE : Finset (XEdge V E Δ))


/-- No hidden choice of a raw tape for a clean word. -/
theorem accepts_iff (z : Fin (n + 1) → Letter) :
    AcceptsTape H pf ps U x rank blockV blockE (fun _ (a : Letter) => a) z ↔ ∃ y, encode y = z ∧ Accepted H pf ps U x rank blockV blockE (List.ofFn y) := by
  constructor
  · rintro ⟨y, hy, ht⟩
    exact ⟨y, funext fun i => (hy i).symm, ht⟩
  · rintro ⟨y, rfl, ht⟩
    exact ⟨y, fun _ => rfl, ht⟩

theorem accepts_encode (y : Fin (n + 1) → Dart) :
    AcceptsTape H pf ps U x rank blockV blockE (fun _ (a : Letter) => a) (encode y) ↔ Accepted H pf ps U x rank blockV blockE (List.ofFn y) := by
  rw [accepts_iff]
  constructor
  · rintro ⟨y', he, ha⟩
    exact (encode_injective he) ▸ ha
  · exact fun ha => ⟨y, rfl, ha⟩

open Classical in
/-- The fixed-length set of residual oriented cycles surviving the local tests. -/
def wordsAt (n : ℕ) : Finset (List Dart) :=
  (OCyc H pf ps U x).filter (fun c => c.length = n + 1 ∧ Accepted H pf ps U x rank blockV blockE c)

theorem mem_wordsAt {c : List Dart} :
    c ∈ wordsAt H pf ps U x rank blockV blockE n ↔ c.length = n + 1 ∧ Accepted H pf ps U x rank blockV blockE c := by
  classical
  rw [wordsAt, mem_filter]
  exact ⟨fun hc => hc.2, fun hc => ⟨(mem_OCyc H pf ps).mpr hc.2.1, hc⟩⟩

open Classical in
theorem sum_words (n : ℕ) (g : List Dart → ℝ) :
    (∑ y : Fin (n + 1) → Dart, if Accepted H pf ps U x rank blockV blockE (List.ofFn y) then g (List.ofFn y) else 0) =
      ∑ c ∈ wordsAt H pf ps U x rank blockV blockE n, g c := by
  rw [← sum_filter]
  refine sum_bij (fun y _ => List.ofFn y) ?_ ?_ ?_ ?_
  · intro y hy
    exact (mem_wordsAt H pf ps U x rank blockV blockE).mpr
      ⟨List.length_ofFn, (mem_filter.mp hy).2⟩
  · intro y _ z _ he
    exact List.ofFn_injective he
  · intro c hc
    obtain ⟨hl,ha⟩ := (mem_wordsAt H pf ps U x rank blockV blockE).mp hc
    obtain ⟨y,hy,_⟩ := index_unique hl
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, by rw [hy]; exact ha⟩, hy⟩
  · intro y _
    rfl

/-- Killed final positions get zero endpoint weight. -/
def lastWeight : Letter → ℝ
  | none => 0
  | some f => endpoint f

include hΔ in
theorem lastWeight_mem (a : Letter) : 0 ≤ lastWeight a ∧ lastWeight a ≤ 1 := by
  cases a
  · exact ⟨le_rfl, zero_le_one⟩
  · exact endpoint_mem hΔ _

def lastQuery (hΔ : 2 ≤ Δ) (n : ℕ) : PairFactor (n+1) Letter where
  a := Fin.last n
  b := Fin.last n
  φ a _ := lastWeight a
  abs_le a _ := by
    obtain ⟨hp,hu⟩ := lastWeight_mem hΔ a
    exact (abs_of_nonneg hp).trans_le hu

/-- Exactly N²+1 nonnegative acceptance factors: one endpoint and N² pair tests. -/
def checks (hΔ : 2 ≤ Δ) (n : ℕ) : Fin ((n+1)*(n+1)+1) → PairFactor (n + 1) Letter :=
  Fin.cons (lastQuery hΔ n) (factors H pf ps U x rank blockV blockE (fun _ (a : Letter) => a))


theorem checks_nonneg (i : Fin ((n+1)*(n+1)+1)) (z : Fin (n+1) → Letter) :
    0 ≤ (checks H pf ps U x rank blockV blockE hΔ n i).toFactor.φ z := by
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [checks, Fin.cons_zero]
    exact (lastWeight_mem hΔ (z (Fin.last n))).1
  · rw [checks, Fin.cons_succ]
    exact factors_nonneg _ _ _ _ _ _ _ _ _ _ _

open Classical in
theorem checks_exact (z : Fin (n+1) → Letter) :
    prodFactors (fun i : Fin ((n+1)*(n+1)+1) => (checks H pf ps U x rank blockV blockE hΔ n i).toFactor) z = if AcceptsTape H pf ps U x rank blockV blockE (fun _ (a : Letter) => a) z then lastWeight (z (Fin.last n)) else 0 := by
  unfold prodFactors checks
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  change lastWeight (z (Fin.last n)) * prodFactors
    (fun ij => (factors H pf ps U x rank blockV blockE (fun _ (a : Letter) => a) ij).toFactor) z = _
  rw [factors_exact]
  split_ifs <;> simp

/-- Raw integration with arbitrary observable. Only the values on clean words matter.
No lower bound or division by the acceptance probability is needed. -/
theorem integrate (n : ℕ) (F : (Fin (n+1) → Letter) → ℝ) (g : List Dart → ℝ)
    (hF : ∀ y : Fin (n+1) → Dart, F (encode y) = g (List.ofFn y)) :
    3 * dR Δ * (tape H pf ps U x hΔ hinj n).integral
        (fun z => prodFactors (fun i : Fin ((n+1)*(n+1)+1) =>
          (checks H pf ps U x rank blockV blockE hΔ n i).toFactor) z * F z) =
      ∑ c ∈ wordsAt H pf ps U x rank blockV blockE n, wordWeight c * g c := by
  classical
  rw [MarkovForest.integral, mul_sum, ← sum_words H pf ps U x rank blockV blockE n
    (fun c => wordWeight c * g c)]
  symm
  refine Fintype.sum_of_injective encode encode_injective _ _ (fun z hz => ?_) (fun y => ?_)
  · have hbad : ¬ AcceptsTape H pf ps U x rank blockV blockE (fun _ (a : Letter) => a) z := by
      intro h
      obtain ⟨y,hy,_⟩ := (accepts_iff H pf ps U x rank blockV blockE z).mp h
      exact hz ⟨y,hy⟩
    rw [checks_exact H pf ps U x hΔ rank blockV blockE, if_neg hbad]
    simp
  · rw [tape_law, checks_exact H pf ps U x hΔ rank blockV blockE, hF]
    by_cases ha : Accepted H pf ps U x rank blockV blockE (List.ofFn y)
    · rw [if_pos ha, if_pos ((accepts_encode H pf ps U x rank blockV blockE y).mpr ha)]
      have hw := endpoint_restore H pf ps U x hΔ ha.1
      rw [List.getLast_ofFn_succ] at hw
      simp only [encode, lastWeight]
      rw [← hw]
      ring
    · rw [if_neg ha, if_neg (mt (accepts_encode H pf ps U x rank blockV blockE y).mp ha)]
      simp

/-- Unary signed observations. A killed position contributes zero. -/
def signed : Letter → ℝ
  | none => 0
  | some f => signedRatio H pf ps f

include hΔ in
theorem signed_bound (ht : ∀ e, |H.t e| ≤ 1 / dR Δ) (a : Letter) :
    |signed H pf ps a| ≤ 1 := by
  cases a
  · simp [signed]
  · exact signedRatio_bound H pf ps hΔ ht _

theorem integrate_signed (n : ℕ) :
    3 * dR Δ * (tape H pf ps U x hΔ hinj n).integral
        (fun z => prodFactors (fun i : Fin ((n+1)*(n+1)+1) =>
          (checks H pf ps U x rank blockV blockE hΔ n i).toFactor) z *
            ∏ i, signed H pf ps (z i)) =
      ∑ c ∈ wordsAt H pf ps U x rank blockV blockE n,
        (c.map (fun f => (H.expand Δ pf ps).t f.1)).prod := by
  rw [integrate H pf ps U x hΔ hinj rank blockV blockE n _
    (fun c => (c.map (signedRatio H pf ps)).prod)]
  · exact sum_congr rfl (fun c _ => signedRatio_restore H pf ps hΔ c)
  · intro y
    rw [List.map_ofFn, Fin.prod_ofFn]
    rfl

end CriticalCounting.Ising.PortEvents.Raw

