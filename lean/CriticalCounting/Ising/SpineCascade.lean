import CriticalCounting.Ising.SpinePlan

/-!
# Whole-tree replacement for the supplied tables, with no existential retargeting

The root estimate is exactly the weighted list held in T at the empty
address. Every other address below is the ordinal of the actual child
job, not a parameter chosen by the signed-analysis proof.

Integration notes (review). Scope (review 2026-12-13). `budget` is the arithmetic Σ_j (nodes(topAt s j)+1)·N + N = (s.nodes+1)·N (Route.children_sum). `cascade` is a recursion on s.nodes over Visit-reachable (τ,s). For every Fintype Z and every frame e with fits e (Φ τ) it gives Pool.Hybrid NP M L ((s.nodes+1)·NP) ζ γ from value e (Inner.target … s) to value e (output T τ). The children are replaced through Route.siblings, with f j = target (topAt s j) and g j = output T (next τ s j). The start is identified through Stack.full_target, the parent rows come from Plan.rows, and Post.stitch joins them. `root` specializes to the point frame start p. It gives a Pool.Hybrid of exactly (r.nodes+1)·NP steps, dead rows included, from Retain.mean X A U (capLaw A z wEnv ξ B) z wEnv r p to est := output T [] p ∅ = Σ_i T.prob [] p i · signal (p,∅) (T.pick [] p i). This endpoint is fixed by T and depends on no frame or witness. Hypotheses: injective rank, 0 < ξ, Down, Capped, valid, |t| ≤ 1/dR, 2 ≤ Δ, injective endPort, and Supported and Checks for the supplied table T. This closes SpinePlan open items (b) (shape induction), (c) (top identification) and the padding part of (d): every r in layer k has r.nodes = k, so R = (k+1)·NP is already uniform. It also closes the corresponding items of SpineRoute (C), SpineStack (b) and SpineMix (iii). Not stated: the corollary feeding `root` into SpineCertified.stored_query. That corollary would take z := Z₀ and ξ := (ξ:ℝ), so that Law = L₀, and est s := output (T s) [] p ∅ for a per-shape family of tables (the [] row is shape-specific), with R := (k+1)·nP via mem_layer. Down is stored_down. Capped (capLaw_capped with T₀ = Tstar(2ξ)) and valid (table_valid_strict with S := T₀) follow from certified and canonical_stability but are not stated for Z₀. After that composition the remaining premises of stored_query are hm, hζ, hγ, hs and hR with R = (k+1)·nP, which SpineSchedule.charges with L = R = (k+1)·nP supplies arithmetically (not composed), together with Supported ∧ Checks for every T s. Checks is the substantive open item. It is a hypothesis quantified over all exteriors O of every Fintype Z with the exact unsigned column, each asking for a numerical-existential Pool.Swap. Discharging it from PacketQ.graph_swap needs the following:
- the congruence lemma (picker outputs depend on O only through ψ, so one fixed T serves all O);
- Oracle O ψ ζ for a computed column;
- Minimizes;
- DataOK/Packaged buffers (Table has no data field);
- the floor γ ≤ Σ rowIntegral (stored_floor with SpineSchedule.floor_le, γ = 1/floorDen, for z = Z₀ only);
- NP·(arity s+1) ≤ L.
Triviality. With a generic z, z ≡ 0 makes both sides 0. After z := Z₀, hy is required only where 0 < Z₀ s p, and there Supported forces root mass one. An exact-enumeration table (NP·M ≥ |candidates|, prob = law, pick listing the candidates) still satisfies Supported ∧ Checks through the b = a disjunct, with est = mean. The composite is therefore a sampled-estimator statement only for tables with M as in SpineSchedule.samples, and no such table is constructed. On its own, the premise hy of stored_query remains satisfiable by R = 0, est = mean. Plan.cascade shares its short name with Post.cascade (both namespaces are opened here). This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-cascade (sha256 c0dd9dd8...); rechecked here.
-/

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Plan
open AncestorMask WeightedMultigraph Retain Device Siblings Bundle
open Post Proposal PortEvents WalkNorm Stack Mix Route _root_.CriticalCounting.Ising.Spine.Inner

theorem budget (N : ℕ) (s : PlaneShape) :
    (∑ j : Fin (arity s), ((topAt s j.val).nodes + 1) * N) + N = (s.nodes+1)*N := by
  rw [← sum_mul, Route.children_sum, add_mul, one_mul]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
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


local notation "Y" => stages G pf ps U rank hΔ hinj ht B z S valid
local notation "Φ" => Route.phi (W := fun t => World V E Δ t B) Y p
local notation "Out" => output G pf ps rank T
local notation "Goal" => target X A U Law z wEnv
local notation "OK" => Checks G pf ps U p rank hΔ hinj ht B z S valid r T L ζ γ

/-- Every step of the replacement occurs at the prescribed occurrence
and port. The bound counts dead rows too, charged as identity steps. -/
theorem cascade (hr : Function.Injective rank) (hξ : 0 < ξ)
    (down : Down X A U Law z) (cap : Capped Law ξ wEnv)
    (htab : Supported G pf ps U rank B z r T ξ) (ok : OK)
    {τ : Address} {s : PlaneShape} (h : Visit r τ s)
    {Z : Type} [Fintype Z] (e : Frame Port Z) (he : fits e (Φ τ)) :
    Pool.Hybrid NP M L ((s.nodes+1)*NP) ζ γ (value e (Goal s)) (value e (Out τ)) := by
  let f := fun j : Fin (arity s) => Goal (topAt s j.val)
  let g := fun j : Fin (arity s) => Out (Route.next τ s j)
  let R := fun j : Fin (arity s) => ((topAt s j.val).nodes + 1) * NP
  have hw := weight_cap G pf ps ht
  have hf (j) : UnitBound (f j) :=
    abs_target X A U Law z wEnv down cap hw (topAt s j.val)
  have hg (j) : UnitBound (g j) :=
    output_bound G pf ps rank T (Route.next τ s j) hw
  have child (j : Fin (arity s)) (u : Frame Port (Post.State Port Z (World V E Δ s B)))
      (hu : fits u (pass (Φ τ) (Y s) j)) :
      Pool.Hybrid NP M L (R j) ζ γ (value u (f j)) (value u (g j)) := by
    exact cascade hr hξ down cap htab ok (h.child j) u hu
  have hs := Route.siblings e (Φ τ) he (Y s) f g hf hg R child univ
  have hop : (X).IsOrientation A := Polymer.admissible G pf ps rank
    (G.degree_expand_le pf ps hinj) (expand_isLoopless_of_inj G pf ps hinj) hr
  have first : full e (Y s) f = value e (Goal s) :=
    Stack.full_target G pf ps U rank hΔ hinj ht s B z S (valid s) e hop hr hξ down cap
  have last : (fun j => if j ∈ (univ : Finset (Fin (arity s))) then g j else f j) = g := by
    simp
  rw [first,last] at hs
  have hall := Post.stitch hs (rows G pf ps U p rank hΔ hinj ht B z S valid r T
    hr down htab ok h e he)
  dsimp only [R] at hall
  rwa [budget] at hall
termination_by s.nodes
decreasing_by exact Route.top_lt s _

/-- The concrete root estimate is the profile of the specific initial
row and does not depend on the analysis frame or its witness. -/
theorem root (hr : Function.Injective rank) (hξ : 0 < ξ)
    (down : Down X A U Law z) (cap : Capped Law ξ wEnv)
    (htab : Supported G pf ps U rank B z r T ξ) (ok : OK) :
    Pool.Hybrid NP M L ((r.nodes+1)*NP) ζ γ (mean X A U Law z wEnv r p)
      (Out [] p ∅) := by
  have result := cascade G pf ps U p rank hΔ hinj ht B z S valid r T
    hr hξ down cap htab ok Visit.start (Route.start p) (fits_start Y p)
  rwa [value_start, value_start, target_root] at result

end CriticalCounting.Ising.Spine.Plan
