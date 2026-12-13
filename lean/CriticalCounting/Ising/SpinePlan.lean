import CriticalCounting.Ising.SpineMix
import CriticalCounting.Ising.SpineRoute

/-!
# Deterministic row plans and the one-node replacement theorem

An input here is a *fixed* table of normalized root sample weights and
decoded trees. The only live rows consulted are located by Route.Visit.
Local correctness is required against all signed exteriors having exactly
the specified unsigned column. The choice of samples must be the same
for all those exteriors. This file never re-selects a pair of witnesses.

Integration notes (review). Scope (review 2026-12-13). This module gives the parent step for one occurrence, with fixed outputs. A Table fixes, independently of any exterior, the row weights prob τ x i and the trees pick τ x i, indexed by address, port and ID in Fin NP × Fin M. `output τ` is the Mix.profile of row τ, with UnitBound from `output_bound`.

`Supported` is a hypothesis over Visit-reachable addresses. Dead rows are all zero; live rows have mass one, with candidate trees of positive capLaw law on nonzero weights. `child_support` turns it into Mix's Catalogue for the parent's child pool, so the same table serves as the children's outputs and as the parent's fixed child catalogue.

`Checks` is a HYPOTHESIS, not a theorem. For every live reachable row and every exterior O of any Fintype Z with exactAvoid O = Φ τ x, it asks for a Pool.Swap from (Σ momentAt)/(Σ rowIntegral) to Σ_i prob · treeValue O (pick). This is exactly the form of the conclusion of Bundle/PacketSwap.graph_swap. The samples and weights are fixed across all such O, but the Swap witnesses Q, J, H, F are still chosen per O, and Swap remains a numerical existential.

`rows` composes Mix.row, Stack.dead, Mix.read_profile, Stack.full_value and Post.row_sum. Given injective rank, Down (used only for 0 ≤ z), Supported and Checks, for every reachable (τ,s), every Z and every frame e with fits e (Φ τ), it gives Pool.Hybrid with exactly NP steps (dead entries reflexive) from full e (Stack.parent s) (outputs at next τ s j) to value e (output τ). The endpoint does not depend on e. Because Φ (next τ s j) is definitionally pass (Φ τ) (Y s) j, frames pushed by Route.fits_push meet the fits premise.

What this closes, conditional on Checks:
- the entrywise composition in SpineMix open item (i);
- the frame-uniform shape that Route.siblings' child hypothesis needs.

What stays open:
(a) Supported ∧ Checks for any concrete table. This needs a congruence lemma: realPick, Minimizes, Weights and Rep depend on O only through ψ. Spine.Positive.kernel reads no E.π or E.outside, but no lemma states this. It also needs DataOK/Packaged buffers (Table has no data field), Oracle for a computed column (SpineRoute (B)), the floor hQ linked to γ via stored_floor, hs, and L ≥ NP·(arity s+1).
(b) The induction over addresses and shapes that composes Route.siblings with rows, together with the exact-profile (Kids) recursion.
(c) The top identification of mean X A U L₀ Z₀ wEnv s p with full (start p) (Stack.parent s) Kids, and est s = output [] p ∅.
(d) Padding to a uniform R (natural count (k+1)·NP on layer k) and R·rowCost ≤ devTape.

The Pool.Hybrid premise of SpineLayer.canonical_query / SpineCertified.stored_query therefore remains unconstructed and satisfiable by R = 0, est = mean. With z ≡ 0, Supported and Checks hold trivially. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-plan (sha256 8d482721...); rechecked here.
-/

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Plan
open AncestorMask WeightedMultigraph Retain Device Siblings Bundle
open Post Proposal PortEvents WalkNorm Stack Mix Route

structure Table (V E I : Type) [Fintype I] where
  prob : Address → V → I → ℝ
  pick : Address → V → I → Retain.Tree E
  nn : ∀ τ x i, 0 ≤ prob τ x i
  sub : ∀ τ x, ∑ i, prob τ x i ≤ 1

variable {V E I Z : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype I] [Fintype Z]

def childPool (T : Table V E I) (τ : Address) (s : PlaneShape) : Micro.Pool (arity s) V I :=
  ⟨fun j => T.prob (Route.next τ s j), fun j => T.nn (Route.next τ s j),
    fun j => T.sub (Route.next τ s j)⟩

def childIds (T : Table V E I) (τ : Address) (s : PlaneShape) (j : Fin (arity s)) :=
  T.pick (Route.next τ s j)

variable {Δ M L : ℕ} {ξ ζ γ : ℝ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / dR Δ)
  (B : ℕ) (z : PlaneShape → (V × Fin Δ) → ℝ) (S : (V × Fin Δ) → ℝ)
  (valid : ∀ s v, Batch.Valid (table z s v) (S v))
  (r : PlaneShape)
  (T : Table (V × Fin Δ) (XEdge V E Δ) (Fin (Fintype.card (V × Fin Δ)) × Fin M))

local notation "Port" => V × Fin Δ
local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "Law" => capLaw A z wEnv ξ B
local notation "NP" => Fintype.card (V × Fin Δ)

def stages (s : PlaneShape) : Stage Port (Fin (arity s)) (World V E Δ s B) :=
  parent G pf ps U rank hΔ hinj ht s B z S (valid s)

local notation "Y" => stages G pf ps U rank hΔ hinj ht B z S valid
local notation "Φ" => Route.phi (W := fun t => World V E Δ t B) Y p

def output (τ : Address) : Profile Port :=
  profile X A wEnv (T.prob τ) (T.pick τ)

local notation "Out" => output G pf ps rank T

theorem output_bound (τ : Address) (hw : ∀ e, |(X).t e| ≤ wEnv e) : UnitBound (Out τ) :=
  profile_bound X A wEnv hw _ _ (T.nn τ) (T.sub τ)

/-- Normalization and genuine support of every used row. Dropped rows
are all zero. No condition is imposed on an unreachable address. -/
def Supported (ξ : ℝ) : Prop :=
  ∀ {τ s}, Visit r τ s → ∀ x,
    (z s x = 0 → ∀ i, T.prob τ x i = 0) ∧
    (0 < z s x → (∑ i, T.prob τ x i) = 1 ∧
      ∀ i, T.prob τ x i ≠ 0 →
        T.pick τ x i ∈ candidates X A U x s ∧
        0 < law X A U (capLaw A z wEnv ξ B) z s x (T.pick τ x i))

theorem child_support (htab : Supported G pf ps U rank B z r T ξ)
    {τ s} (h : Visit r τ s) :
    Catalogue (ξ := ξ) G pf ps U rank s B z (childPool T τ s) (childIds T τ s) :=
  fun j v => (htab (h.child j) v).2

/-- The local certificate must be delivered for the specific rows T,
on the actual unsigned ancestor column. In particular T is not chosen
after seeing the signed exterior O. -/
def Checks (L : ℕ) (ζ γ : ℝ) : Prop :=
  ∀ {τ s}, Visit r τ s → ∀ x, 0 < z s x →
    ∀ {Z : Type} [Fintype Z] (O : Positive.Exterior Z Port),
      Positive.exactAvoid O = Φ τ x →
      Pool.Swap NP M L ζ γ
        ((∑ i : Fin NP, momentAt G pf ps U x rank hΔ hinj ht s B z S (valid s)
            (childPool T τ s) (childIds T τ s) O i.val) /
          ∑ i : Fin NP, rowIntegral G pf ps U x rank hΔ hinj s B z i.val)
        (∑ i, T.prob τ x i * treeValue G pf ps x rank O (T.pick τ x i))

local notation "OK" => Checks G pf ps U p rank hΔ hinj ht B z S valid r T L ζ γ

/-- Parent transition, after its children have been replaced by their
prescribed lists. Exactly one swap per entry, including dead rows. -/
theorem rows (hr : Function.Injective rank) (down : Down X A U Law z)
    (htab : Supported G pf ps U rank B z r T ξ) (ok : OK)
    {τ s} (h : Visit r τ s) (e : Frame Port Z) (he : fits e (Φ τ)) :
    Pool.Hybrid NP M L NP ζ γ
      (full e (Y s) (fun j => Out (Route.next τ s j)))
      (value e (Out τ)) := by
  let g := fun j : Fin (arity s) => Out (Route.next τ s j)
  let f := atEntry (Y s) g
  let a := fun x => against (e.row x) x f
  let b := fun x => against (e.row x) x (Out τ)
  have step (x : Port) : Pool.Swap NP M L ζ γ (a x) (b x) := by
    rcases (down s x).1.eq_or_lt with hx | hx
    · left
      have hz := (htab h x).1 hx.symm
      dsimp only [a,b,f,stages]
      simp [against, output, profile, hz,
        Stack.dead G pf ps U x rank hΔ hinj ht s B z S (valid s) hx.symm]
    · have hh := ok h x hx (e.row x) (he x)
      have hh' := Mix.row G pf ps U x rank hΔ hinj ht s B z S (valid s)
        (childPool T τ s) (childIds T τ s) (e.row x) hr
        (child_support G pf ps U rank B z r T htab h) hx
      have hw := read_profile G pf ps x rank (e.row x) (T.prob τ) (T.pick τ)
      rw [← hh', ← hw] at hh
      exact hh
  rw [full_value]
  have hs := row_sum a b step univ
  rw [card_univ] at hs
  exact hs

end CriticalCounting.Ising.Spine.Plan
