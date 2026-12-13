import CriticalCounting.Ising.EqualityPort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The nonbacktracking proposal on the port expansion: definitions and the row bound

This file formalizes the second paragraph of Section 1.1 ("An exact reduction to a subcubic
graph") of *Critical Ising and Hard-Core Counting: compact self-contained proof*, up to (and
including) the loose-root law; the statements about words are in
`CriticalCounting.Ising.Proposal.Words`.

> For analysis, give internal edges weight `1` and external edges weight `1/d`, denoted by `w`.
> Consider a directed incoming edge `e` of a port. Let `h(e) = 1` after an external edge. After an
> internal edge, let `h(e)` be the number of ports, including the current port, remaining in its
> direction along the original port path, divided by `d`. In all cases `1/d ≤ h(e) ≤ 1`. Define the
> nonbacktracking proposal `P(e,f) = w(f) h(f)/h(e)` on present forward edges, with any remaining
> probability assigned to killing. For an internal arrival the two possible contributions are one
> external exit and one shorter interval of ports. For an external arrival the two internal
> directions partition the other `d` ports. This proves the row bound even after deletions. A
> present forward edge always has probability at least `1/d`. At a loose initial vertex choose the
> first edge with probability `w(f)h(f)/3`. ...

Here `d = Δ - 1`.

## Setting

We work with the equality-port expansion `X = H.expand Δ pf ps` of an arbitrary weighted multigraph
`H` (file `CriticalCounting.Ising.EqualityPort`): ports `V × Fin Δ`, internal edges
`inl (v, i) : (v, i) — (v, i + 1)` and one external edge `inr e : (fst e, pf e) — (snd e, ps e)` for
each edge `e` of `H`.  The only structural hypothesis used is the one under which
`degree_expand_le` holds: distinct edge-ends are attached to distinct ports
(`Function.Injective (H.endPort pf ps)`).  For a simple graph `G` with a port assignment `Pa` this
is `endPort_injective`, and the main bound is restated for `portExpansion t Pa`
(`portExpansion_row_sum_le`).

* A *dart* (directed edge) of a weighted multigraph with edge type `E` is a pair `(e, b) : E × Bool`;
  `(e, true)` runs from `fst e` to `snd e` and `(e, false)` back (`dartTail`, `dartHead`, `rev`).
  `XDart V E Δ` is the type of darts of the expansion.  The internal dart `(inl (v, i), true)` runs
  "up" from `(v, i)` to `(v, i + 1)`, and `(inl (v, i), false)` runs "down" from `(v, i + 1)` to
  `(v, i)`.
* `w f = 1` for internal darts and `w f = 1/d` for external darts.
* `h f = 1` for external darts; for an internal dart `h f = #R / d` where `R` is the set of ports
  remaining in its direction, including the current port (its head): `Finset.Ici` of the head index
  for an up dart and `Finset.Iic` of the head index for a down dart.  So `h = (Δ - 1 - i)/d` for the
  up dart `(v, i) → (v, i + 1)` and `h = (i + 1)/d` for the down dart `(v, i + 1) → (v, i)`
  (`h_eq`, with the numerators `hNum`).
* The residual is an arbitrary `U : Finset (V × Fin Δ)`; a dart is *present* if both endpoints lie
  in `U` (`Present`).  `Step U e f`: `f` is a present forward nonbacktracking continuation of `e`,
  i.e. `tail f = head e`, `f ≠ rev e` and `f` is present.
* `proposal U e f = w f * h f / h e` if `Step U e f`, and `0` otherwise; `killProb U e` is the
  remaining mass `1 - ∑ f, proposal U e f`.
* `rootLaw U x f = w f * h f / 3` if `f` is a present dart leaving the loose root port `x`, and `0`
  otherwise.

## Main results

* `inv_le_h`, `h_le_one`: `1/d ≤ h(e) ≤ 1` for every dart.
* `row_sum_le`: **the row bound** `∑_f P(e, f) ≤ 1` for every dart `e` and every residual `U`
  (via `outWeight_rev_le`: the forward weight `∑_{f} w(f) h(f)` out of the head of `e`, excluding
  `rev e`, is at most `h(e)`); `killProb_nonneg`; `portExpansion_row_sum_le`.
* `inv_le_proposal`: a present forward edge has probability at least `1/d`.
* `rootLaw_sum_le'`, `rootLaw_sum_le`: the loose-root first-step law has total mass at most
  `(1 + 1/d)/3 ≤ 1`.

## Deviations from the paper

* The paper assumes `Δ ≥ 3` (so `d ≥ 2`); everything here only needs `2 ≤ Δ` (`d ≥ 1`).
* The paper's construction is for a simple graph with distinct ports; here the construction is for
  any weighted multigraph `H` and port maps with injective `endPort` (loops of `H` attached to two
  distinct ports are allowed).  Edge parameters `t` play no role.
* Reading of "present forward edges": `f` leaves the head of `e`, `f ≠ rev e` (nonbacktracking), and
  both endpoints of `f` lie in `U`.  The row bound and the lower bound are proved for every dart `e`
  (present or not).  "Loose initial vertex" is read as a start at a port `x` with no incoming dart,
  the first dart being any present dart leaving `x`.
* `h` of an external dart is defined to be `1` literally; the formula `h = hNum / d` with
  `hNum = d` for external darts holds under `2 ≤ Δ` (`h_eq`).
-/

noncomputable section

open Finset

namespace CriticalCounting.Ising.Proposal

open WeightedMultigraph

variable {V E : Type*}

/-! ### Darts of a weighted multigraph -/

/-- The tail of a dart: `(e, true)` leaves `fst e`, `(e, false)` leaves `snd e`. -/
def dartTail (X : WeightedMultigraph V E) : E × Bool → V
  | (e, true) => X.fst e
  | (e, false) => X.snd e

/-- The head of a dart: `(e, true)` enters `snd e`, `(e, false)` enters `fst e`. -/
def dartHead (X : WeightedMultigraph V E) : E × Bool → V
  | (e, true) => X.snd e
  | (e, false) => X.fst e

/-- The reverse of a dart. -/
def rev (f : E × Bool) : E × Bool := (f.1, !f.2)

/-! ### Darts, the weight `w` and the function `h` on the port expansion -/

/-- The darts of the port expansion with `Δ` ports per vertex: internal edges are indexed by
`V × Fin (Δ - 1)`, external edges by `E`. -/
abbrev XDart (V E : Type*) (Δ : ℕ) := ((V × Fin (Δ - 1)) ⊕ E) × Bool

/-- `d = Δ - 1`, as a real number. -/
abbrev dR (Δ : ℕ) : ℝ := ((Δ - 1 : ℕ) : ℝ)

variable {Δ : ℕ}

/-- The weight `w`: `1` on internal darts, `1/d` on external darts. -/
def w : XDart V E Δ → ℝ
  | (Sum.inl _, _) => 1
  | (Sum.inr _, _) => 1 / dR Δ

/-- The function `h` of the paper: `1` after an external edge; after an internal edge, the number
of ports remaining in its direction along the port path, including the current port (the head),
divided by `d`.  The up dart `(inl p, true)` enters `portHi p`, and the remaining ports are those
with index `≥` that of `portHi p`; the down dart `(inl p, false)` enters `portLo p`, and the
remaining ports are those with index `≤` that of `portLo p`. -/
def h : XDart V E Δ → ℝ
  | (Sum.inl p, true) => (#(Finset.Ici (portHi (Δ := Δ) p).2) : ℝ) / dR Δ
  | (Sum.inl p, false) => (#(Finset.Iic (portLo (Δ := Δ) p).2) : ℝ) / dR Δ
  | (Sum.inr _, _) => 1

/-- The numerator `d · h`: `Δ - 1 - i` for the up dart `(v, i) → (v, i + 1)`, `i + 1` for the
down dart `(v, i + 1) → (v, i)`, and `d = Δ - 1` for external darts. -/
def hNum : XDart V E Δ → ℕ
  | (Sum.inl p, true) => Δ - 1 - p.2
  | (Sum.inl p, false) => p.2 + 1
  | (Sum.inr _, _) => Δ - 1

/-- The external dart attached to an edge-end: `inl e` (the `fst`-end of `e`) gives the dart
`(inr e, true)` leaving `(fst e, pf e)`, and `inr e` gives `(inr e, false)` leaving
`(snd e, ps e)`. -/
def extDart : E ⊕ E → XDart V E Δ
  | Sum.inl e => (Sum.inr e, true)
  | Sum.inr e => (Sum.inr e, false)

lemma dR_pos (hΔ : 2 ≤ Δ) : 0 < dR Δ := by
  unfold dR
  exact_mod_cast (show 0 < Δ - 1 by omega)

lemma one_le_dR (hΔ : 2 ≤ Δ) : 1 ≤ dR Δ := by
  unfold dR
  exact_mod_cast (show 1 ≤ Δ - 1 by omega)

lemma natDiv_le {a b : ℕ} (hab : a ≤ b) : (a : ℝ) / dR Δ ≤ (b : ℝ) / dR Δ :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg _)

/-- `h = hNum / d`. -/
lemma h_eq (hΔ : 2 ≤ Δ) (f : XDart V E Δ) : h f = (hNum f : ℝ) / dR Δ := by
  obtain ⟨p | e, _ | _⟩ := f
  · simp only [h, hNum, Fin.card_Iic, portLo]
  · simp only [h, hNum, Fin.card_Ici, portHi]
    congr 2
    omega
  · simp only [h, hNum]
    exact (div_self (dR_pos hΔ).ne').symm
  · simp only [h, hNum]
    exact (div_self (dR_pos hΔ).ne').symm

/-- `h` of the up dart `(v, i) → (v, i + 1)` is `(Δ - 1 - i)/d = (d - i)/d`. -/
lemma h_up (hΔ : 2 ≤ Δ) (p : V × Fin (Δ - 1)) :
    h (E := E) (Sum.inl p, true) = ((Δ - 1 - p.2 : ℕ) : ℝ) / dR Δ :=
  h_eq hΔ _

/-- `h` of the down dart `(v, i + 1) → (v, i)` is `(i + 1)/d`. -/
lemma h_down (hΔ : 2 ≤ Δ) (p : V × Fin (Δ - 1)) :
    h (E := E) (Sum.inl p, false) = ((p.2 + 1 : ℕ) : ℝ) / dR Δ :=
  h_eq hΔ _

lemma one_le_hNum (hΔ : 2 ≤ Δ) (f : XDart V E Δ) : 1 ≤ hNum f := by
  obtain ⟨p | e, _ | _⟩ := f
  · simp only [hNum]; omega
  · have := p.2.isLt
    simp only [hNum]; omega
  · simp only [hNum]; omega
  · simp only [hNum]; omega

lemma hNum_le (f : XDart V E Δ) : hNum f ≤ Δ - 1 := by
  obtain ⟨p | e, _ | _⟩ := f
  · have := p.2.isLt
    simp only [hNum]; omega
  · simp only [hNum]; omega
  · simp only [hNum]; omega
  · simp only [hNum]; omega

/-- **`1/d ≤ h`.** -/
theorem inv_le_h (hΔ : 2 ≤ Δ) (f : XDart V E Δ) : 1 / dR Δ ≤ h f := by
  rw [h_eq hΔ, ← Nat.cast_one]
  exact natDiv_le (one_le_hNum hΔ f)

/-- **`h ≤ 1`.** -/
theorem h_le_one (hΔ : 2 ≤ Δ) (f : XDart V E Δ) : h f ≤ 1 := by
  rw [h_eq hΔ, div_le_one (dR_pos hΔ)]
  exact_mod_cast hNum_le f

lemma h_pos (hΔ : 2 ≤ Δ) (f : XDart V E Δ) : 0 < h f :=
  lt_of_lt_of_le (div_pos one_pos (dR_pos hΔ)) (inv_le_h hΔ f)

lemma w_pos (hΔ : 2 ≤ Δ) (f : XDart V E Δ) : 0 < w f := by
  obtain ⟨p | e, b⟩ := f
  · simp [w]
  · simp only [w]
    exact div_pos one_pos (dR_pos hΔ)

lemma wh_nonneg (hΔ : 2 ≤ Δ) (f : XDart V E Δ) : 0 ≤ w f * h f :=
  (mul_pos (w_pos hΔ f) (h_pos hΔ f)).le

/-- `w h ≥ 1/d` for every dart. -/
lemma inv_le_wh (hΔ : 2 ≤ Δ) (f : XDart V E Δ) : 1 / dR Δ ≤ w f * h f := by
  obtain ⟨p | e, b⟩ := f
  · simp only [w, one_mul]
    exact inv_le_h hΔ _
  · simp [w, h]

/-! ### Tails and heads of darts of the expansion -/

section Expansion

variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)

@[simp] lemma tail_up (p : V × Fin (Δ - 1)) :
    dartTail (H.expand Δ pf ps) (Sum.inl p, true) = portLo p := rfl

@[simp] lemma head_up (p : V × Fin (Δ - 1)) :
    dartHead (H.expand Δ pf ps) (Sum.inl p, true) = portHi p := rfl

@[simp] lemma tail_down (p : V × Fin (Δ - 1)) :
    dartTail (H.expand Δ pf ps) (Sum.inl p, false) = portHi p := rfl

@[simp] lemma head_down (p : V × Fin (Δ - 1)) :
    dartHead (H.expand Δ pf ps) (Sum.inl p, false) = portLo p := rfl

@[simp] lemma tail_extDart (s : E ⊕ E) :
    dartTail (H.expand Δ pf ps) (extDart s) = H.endPort pf ps s := by
  cases s <;> rfl

@[simp] lemma head_ext_true (e : E) :
    dartHead (H.expand Δ pf ps) (Sum.inr e, true) = H.endPort pf ps (Sum.inr e) := rfl

@[simp] lemma head_ext_false (e : E) :
    dartHead (H.expand Δ pf ps) (Sum.inr e, false) = H.endPort pf ps (Sum.inl e) := rfl

/-! ### Presence, steps, the proposal and the loose-root law -/

/-- A dart is present in the residual `U` if both of its endpoints are ports of `U`. -/
def Present (U : Finset (V × Fin Δ)) (f : XDart V E Δ) : Prop :=
  dartTail (H.expand Δ pf ps) f ∈ U ∧ dartHead (H.expand Δ pf ps) f ∈ U

/-- `f` is a present forward nonbacktracking continuation of `e` in the residual `U`. -/
def Step (U : Finset (V × Fin Δ)) (e f : XDart V E Δ) : Prop :=
  dartTail (H.expand Δ pf ps) f = dartHead (H.expand Δ pf ps) e ∧ f ≠ rev e ∧
    Present H pf ps U f

open Classical in
/-- The nonbacktracking proposal `P(e, f) = w(f) h(f) / h(e)` on present forward edges of the
residual `U`, and `0` otherwise. -/
def proposal (U : Finset (V × Fin Δ)) (e f : XDart V E Δ) : ℝ :=
  if Step H pf ps U e f then w f * h f / h e else 0

open Classical in
/-- The first-step law at a loose initial port `x`: a present dart `f` leaving `x` is chosen with
probability `w(f) h(f) / 3`. -/
def rootLaw (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (f : XDart V E Δ) : ℝ :=
  if dartTail (H.expand Δ pf ps) f = x ∧ Present H pf ps U f then w f * h f / 3 else 0

lemma proposal_nonneg (hΔ : 2 ≤ Δ) (U : Finset (V × Fin Δ)) (e f : XDart V E Δ) :
    0 ≤ proposal H pf ps U e f := by
  unfold proposal
  split_ifs
  · exact div_nonneg (wh_nonneg hΔ f) (h_pos hΔ e).le
  · exact le_rfl

lemma rootLaw_nonneg (hΔ : 2 ≤ Δ) (U : Finset (V × Fin Δ)) (x : V × Fin Δ)
    (f : XDart V E Δ) : 0 ≤ rootLaw H pf ps U x f := by
  unfold rootLaw
  split_ifs
  · exact div_nonneg (wh_nonneg hΔ f) (by norm_num)
  · exact le_rfl

/-- **A present forward edge has probability at least `1/d`.** -/
theorem inv_le_proposal (hΔ : 2 ≤ Δ) (U : Finset (V × Fin Δ)) (e f : XDart V E Δ)
    (hs : Step H pf ps U e f) : 1 / dR Δ ≤ proposal H pf ps U e f := by
  rw [proposal, if_pos hs]
  have he := h_pos hΔ e
  calc 1 / dR Δ ≤ w f * h f := inv_le_wh hΔ f
    _ ≤ w f * h f / h e := by
      rw [le_div_iff₀ he]
      exact mul_le_of_le_one_right (wh_nonneg hΔ f) (h_le_one hΔ e)

/-! ### The forward weight out of a port -/

section Sums

variable [Fintype V] [Fintype E]

/-- A sum over darts of the expansion, split into up darts, down darts and external darts (indexed
by edge-ends). -/
lemma sum_xdart (F : XDart V E Δ → ℝ) :
    ∑ f, F f = ∑ p, F (Sum.inl p, true) + ∑ p, F (Sum.inl p, false) +
      ∑ s : E ⊕ E, F (extDart s) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type (fun s : E ⊕ E => F (extDart s))]
  simp only [Fintype.sum_bool, extDart, sum_add_distrib]

/-- If `φ` is injective and `F` vanishes off the fibre `φ⁻¹(x)`, then `∑ F ≤ c` as soon as `F ≤ c`
on that fibre (which has at most one point) and `0 ≤ c`. -/
lemma sum_le_of_injective {α β : Type*} [Fintype α] {φ : α → β} (hφ : Function.Injective φ)
    (x : β) (F : α → ℝ) {c : ℝ} (hc : 0 ≤ c) (h0 : ∀ a, φ a ≠ x → F a = 0)
    (hF : ∀ a, φ a = x → F a ≤ c) : ∑ a, F a ≤ c := by
  classical
  by_cases hx : ∃ a, φ a = x
  · obtain ⟨a, ha⟩ := hx
    rw [Finset.sum_eq_single a (fun b _ hb => h0 b fun hb' => hb (hφ (hb'.trans ha.symm)))
      (by simp)]
    exact hF a ha
  · push Not at hx
    rw [Finset.sum_eq_zero fun a _ => h0 a (hx a)]
    exact hc

open Classical in
/-- The forward weight `∑ w(f) h(f)` over the darts `f` leaving the port `x` that satisfy `ok`. -/
def outWeight (x : V × Fin Δ) (ok : XDart V E Δ → Prop) : ℝ :=
  ∑ f, if dartTail (H.expand Δ pf ps) f = x ∧ ok f then w f * h f else 0

/-- Bound on the forward weight out of a port `x`, contribution by contribution: the up dart
leaving `x` contributes at most `n₁/d`, the down dart at most `n₂/d`, and the (at most one) external
dart at most `n₃/d`. -/
theorem outWeight_le (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (x : V × Fin Δ) (ok : XDart V E Δ → Prop) (n₁ n₂ n₃ : ℕ)
    (h₁ : ∀ p, portLo p = x → ok (Sum.inl p, true) → hNum (E := E) (Sum.inl p, true) ≤ n₁)
    (h₂ : ∀ p, portHi p = x → ok (Sum.inl p, false) → hNum (E := E) (Sum.inl p, false) ≤ n₂)
    (h₃ : ∀ s, H.endPort pf ps s = x → ok (extDart s) → 1 ≤ n₃) :
    outWeight H pf ps x ok ≤ ((n₁ + n₂ + n₃ : ℕ) : ℝ) / dR Δ := by
  classical
  have hd := dR_pos hΔ
  rw [outWeight, sum_xdart, Nat.cast_add, Nat.cast_add, add_div, add_div]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine sum_le_of_injective portLo_injective x _ (by positivity) (fun p hp => ?_)
      (fun p hp => ?_)
    · rw [if_neg]
      rintro ⟨hc, -⟩
      exact hp (by simpa using hc)
    · split_ifs with hc
      · rw [w, one_mul, h_eq hΔ]
        exact natDiv_le (h₁ p hp hc.2)
      · positivity
  · refine sum_le_of_injective portHi_injective x _ (by positivity) (fun p hp => ?_)
      (fun p hp => ?_)
    · rw [if_neg]
      rintro ⟨hc, -⟩
      exact hp (by simpa using hc)
    · split_ifs with hc
      · rw [w, one_mul, h_eq hΔ]
        exact natDiv_le (h₂ p hp hc.2)
      · positivity
  · refine sum_le_of_injective hinj x _ (by positivity) (fun s hs => ?_) (fun s hs => ?_)
    · rw [if_neg]
      rintro ⟨hc, -⟩
      exact hs (by simpa using hc)
    · split_ifs with hc
      · have : w (extDart (V := V) (Δ := Δ) s) * h (extDart (V := V) (Δ := Δ) s)
            = ((1 : ℕ) : ℝ) / dR Δ := by
          cases s <;> simp [extDart, w, h]
        rw [this]
        exact natDiv_le (h₃ s hs hc.2)
      · positivity

/-- **The local identity behind the row bound.** The forward weight out of the head of `e`,
excluding the reverse of `e`, is at most `h(e)`.  For an internal arrival the contributions are one
external exit and one shorter interval of ports; for an external arrival the two internal
directions partition the other `d` ports. -/
theorem outWeight_rev_le (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (e : XDart V E Δ) :
    outWeight H pf ps (dartHead (H.expand Δ pf ps) e) (· ≠ rev e) ≤ h e := by
  rw [h_eq hΔ e]
  obtain ⟨q | e₀, _ | _⟩ := e
  · -- down arrival `(v, i + 1) → (v, i)`: the down interval below and one external exit
    refine (outWeight_le H pf ps hΔ hinj _ _ 0 q.2 1 ?_ ?_ ?_).trans (natDiv_le ?_)
    · intro p hp hok
      rw [head_down] at hp
      exact absurd (by rw [portLo_injective hp]; rfl) hok
    · intro p hp _
      rw [head_down] at hp
      have := congrArg (fun y => (y.2 : ℕ)) hp
      simp only [portHi, portLo] at this
      simp only [hNum]
      omega
    · intro _ _ _
      exact le_rfl
    · simp only [hNum]
      omega
  · -- up arrival `(v, i) → (v, i + 1)`: the up interval above and one external exit
    refine (outWeight_le H pf ps hΔ hinj _ _ (Δ - 1 - (q.2 + 1)) 0 1 ?_ ?_ ?_).trans
      (natDiv_le ?_)
    · intro p hp _
      rw [head_up] at hp
      have := congrArg (fun y => (y.2 : ℕ)) hp
      simp only [portHi, portLo] at this
      simp only [hNum]
      omega
    · intro p hp hok
      rw [head_up] at hp
      exact absurd (by rw [portHi_injective hp]; rfl) hok
    · intro _ _ _
      exact le_rfl
    · have := q.2.isLt
      simp only [hNum]
      omega
  · -- external arrival at `(fst e₀, pf e₀)`: the two internal directions
    refine (outWeight_le H pf ps hΔ hinj _ _ (Δ - 1 - (pf e₀ : ℕ)) (pf e₀ : ℕ) 0 ?_ ?_ ?_).trans
      (natDiv_le ?_)
    · intro p hp _
      rw [head_ext_false] at hp
      have := congrArg (fun y => (y.2 : ℕ)) hp
      simp only [portLo, endPort, Sum.elim_inl] at this
      simp only [hNum]
      omega
    · intro p hp _
      rw [head_ext_false] at hp
      have := congrArg (fun y => (y.2 : ℕ)) hp
      simp only [portHi, endPort, Sum.elim_inl] at this
      simp only [hNum]
      omega
    · intro s hs hok
      rw [head_ext_false] at hs
      exact absurd (by rw [hinj hs]; rfl) hok
    · have := (pf e₀).isLt
      simp only [hNum]
      omega
  · -- external arrival at `(snd e₀, ps e₀)`
    refine (outWeight_le H pf ps hΔ hinj _ _ (Δ - 1 - (ps e₀ : ℕ)) (ps e₀ : ℕ) 0 ?_ ?_ ?_).trans
      (natDiv_le ?_)
    · intro p hp _
      rw [head_ext_true] at hp
      have := congrArg (fun y => (y.2 : ℕ)) hp
      simp only [portLo, endPort, Sum.elim_inr] at this
      simp only [hNum]
      omega
    · intro p hp _
      rw [head_ext_true] at hp
      have := congrArg (fun y => (y.2 : ℕ)) hp
      simp only [portHi, endPort, Sum.elim_inr] at this
      simp only [hNum]
      omega
    · intro s hs hok
      rw [head_ext_true] at hs
      exact absurd (by rw [hinj hs]; rfl) hok
    · have := (ps e₀).isLt
      simp only [hNum]
      omega

/-! ### The row bound -/

/-- The row sum of the proposal is at most the forward weight divided by `h(e)`. -/
lemma sum_proposal_le_outWeight (hΔ : 2 ≤ Δ) (U : Finset (V × Fin Δ)) (e : XDart V E Δ) :
    ∑ f, proposal H pf ps U e f ≤
      outWeight H pf ps (dartHead (H.expand Δ pf ps) e) (· ≠ rev e) / h e := by
  classical
  rw [outWeight, Finset.sum_div]
  refine Finset.sum_le_sum fun f _ => ?_
  have he := h_pos hΔ e
  unfold proposal Step
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.1⟩ h2
  · exact div_nonneg (wh_nonneg hΔ f) he.le
  · simp

/-- **Row bound (Section 1.1).** For every incoming dart `e` and every residual port set `U`, the
proposal is substochastic: `∑_f P(e, f) ≤ 1`. -/
theorem row_sum_le (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (U : Finset (V × Fin Δ)) (e : XDart V E Δ) : ∑ f, proposal H pf ps U e f ≤ 1 := by
  have he := h_pos hΔ e
  calc ∑ f, proposal H pf ps U e f
      ≤ outWeight H pf ps (dartHead (H.expand Δ pf ps) e) (· ≠ rev e) / h e :=
        sum_proposal_le_outWeight H pf ps hΔ U e
    _ ≤ h e / h e := div_le_div_of_nonneg_right (outWeight_rev_le H pf ps hΔ hinj e) he.le
    _ = 1 := div_self he.ne'

/-- The killing probability: the mass not assigned to any present forward edge. -/
def killProb (U : Finset (V × Fin Δ)) (e : XDart V E Δ) : ℝ :=
  1 - ∑ f, proposal H pf ps U e f

/-- The killing probability is nonnegative, so `(P(e, ·), kill(e))` is a probability vector. -/
theorem killProb_nonneg (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (U : Finset (V × Fin Δ)) (e : XDart V E Δ) : 0 ≤ killProb H pf ps U e :=
  sub_nonneg.mpr (row_sum_le H pf ps hΔ hinj U e)

lemma sum_proposal_add_killProb (U : Finset (V × Fin Δ)) (e : XDart V E Δ) :
    ∑ f, proposal H pf ps U e f + killProb H pf ps U e = 1 := by
  rw [killProb]
  ring

/-! ### The loose-root law -/

/-- **Loose root.** The first-step law at a loose initial port has total mass at most
`(1 + 1/d)/3`. -/
theorem rootLaw_sum_le' (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (U : Finset (V × Fin Δ)) (x : V × Fin Δ) :
    ∑ f, rootLaw H pf ps U x f ≤ (1 + 1 / dR Δ) / 3 := by
  classical
  have hd := dR_pos hΔ
  have hsum : ∑ f, rootLaw H pf ps U x f ≤ outWeight H pf ps x (fun _ => True) / 3 := by
    rw [outWeight, Finset.sum_div]
    refine Finset.sum_le_sum fun f _ => ?_
    unfold rootLaw
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, trivial⟩ h2
    · exact div_nonneg (wh_nonneg hΔ f) (by norm_num)
    · simp
  have hout : outWeight H pf ps x (fun _ => True) ≤ ((Δ - 1 + 1 : ℕ) : ℝ) / dR Δ := by
    refine (outWeight_le H pf ps hΔ hinj x _ (Δ - 1 - (x.2 : ℕ)) (x.2 : ℕ) 1 ?_ ?_ ?_).trans
      (natDiv_le ?_)
    · intro p hp _
      have := congrArg (fun y => (y.2 : ℕ)) hp
      simp only [portLo] at this
      simp only [hNum]
      omega
    · intro p hp _
      have := congrArg (fun y => (y.2 : ℕ)) hp
      simp only [portHi] at this
      simp only [hNum]
      omega
    · intro _ _ _
      exact le_rfl
    · have := x.2.isLt
      omega
  have hval : ((Δ - 1 + 1 : ℕ) : ℝ) / dR Δ = 1 + 1 / dR Δ := by
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hd.ne']
  calc ∑ f, rootLaw H pf ps U x f ≤ outWeight H pf ps x (fun _ => True) / 3 := hsum
    _ ≤ (1 + 1 / dR Δ) / 3 := by
      rw [← hval]
      exact div_le_div_of_nonneg_right hout (by norm_num)

/-- **Loose root.** The first-step law at a loose initial port has total mass at most `1`. -/
theorem rootLaw_sum_le (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (U : Finset (V × Fin Δ)) (x : V × Fin Δ) : ∑ f, rootLaw H pf ps U x f ≤ 1 := by
  have h1 : 1 / dR Δ ≤ 1 := (div_le_one (dR_pos hΔ)).mpr (one_le_dR hΔ)
  linarith [rootLaw_sum_le' H pf ps hΔ hinj U x]

end Sums

end Expansion

/-! ### Specialization to the port expansion of a simple graph -/

section SimpleGraph

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Row bound on the port expansion `G̃` of a simple graph.** For every port assignment, every
residual port set `U` and every dart `e` of `G̃`, `∑_f P(e, f) ≤ 1`. -/
theorem portExpansion_row_sum_le (t : Sym2 V → ℝ) (Pa : PortAssignment G Δ) (hΔ : 2 ≤ Δ)
    (U : Finset (V × Fin Δ)) (e : XDart V G.edgeSet Δ) :
    ∑ f, proposal (ofSimpleGraph G t) (portFst Pa) (portSnd Pa) U e f ≤ 1 :=
  row_sum_le _ _ _ hΔ (endPort_injective t Pa) U e

/-- **Loose root on the port expansion `G̃` of a simple graph.** -/
theorem portExpansion_rootLaw_sum_le (t : Sym2 V → ℝ) (Pa : PortAssignment G Δ) (hΔ : 2 ≤ Δ)
    (U : Finset (V × Fin Δ)) (x : V × Fin Δ) :
    ∑ f, rootLaw (ofSimpleGraph G t) (portFst Pa) (portSnd Pa) U x f ≤ 1 :=
  rootLaw_sum_le _ _ _ hΔ (endPort_injective t Pa) U x

end SimpleGraph

end CriticalCounting.Ising.Proposal
