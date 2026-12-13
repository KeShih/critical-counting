import CriticalCounting.Ising.SpineInstall

/-!
# Exact compatibility of compressed child laws with the parent row

The product of averages is taken under the independent micro-slot IDs
with the entire parent word, allocation and inherited obstacle fixed.
The exterior weights are then summed, without conditioning them. This
identifies the old side of an actual graph swap with a postorder stage
on the compressed child catalogues, not just a free observable.

Integration notes (review). Scope (review 2026-12-13). This module closes the 'Mix' step recorded as open in SpineInstall's review (SpineStack open item (a)) on live rows. `profile` with P.prob j and pick j (local notation Mixture) is the pool-induced child profile g j v D = Σ_ι P.prob j v ι · signal (v,D) (pick j v ι). `profile_bound` gives UnitBound for any nonnegative weights of total mass ≤ 1 under |H.t| ≤ w. The instance for Mixture (P.nn, P.mass, SpineAssemble.weight_cap) is not stated. `average` (injective rank, Catalogue, Den q ≠ 0) proves Σ_k childMass P R k · signal (x,D) (decoded packed word) = Stack.payoff Mixture D q at a frozen main word, batches included. `read_signal` is the linearity of Bundle.treeValue in the exterior O. `slice` regroups Bundle.momentAt n over main words and exterior atoms. `row` (injective rank, Catalogue, 0 < z s x) proves against O x (Stack.atEntry (Stack.parent s) Mixture) = Σ_{n<NP} momentAt n / Σ_{n<NP} rowIntegral n, with one pooled denominator. Both sides are 0 when that denominator is 0. This is exactly the old side a of Bundle.graph_swap and PacketQ.graph_swap (same momentAt, rowIntegral and O). `read_profile` puts their new side Σ_i p_i · treeValue (d_i) in the same form, against O x (profile p d). Hypotheses: Catalogue enters only through its mass-one clause (moment_expansion) and its candidate-support clause (Install.packed, giving hm). Its positive-law conjunct is unused. Down, Capped, 0 < ξ, orientation and Oracle are not needed. The dead-row case is not stated; it is Stack.dead: the left side is 0. The ratio is not shown to vanish at dead rows, which graph_swap never uses. P, pick is an arbitrary catalogue satisfying Catalogue. 'Compressed child catalogues' in the module docstring is interpretation; no lemma ties P/pick to previous-level outputs. `against` is the per-entry summand of Post.value, but the frame-level form value e (atEntry Y Mixture) = full e Y Mixture (via Stack.full_value) is not stated. Still open toward the Pool.Hybrid premise of SpineLayer.canonical_query / SpineCertified.stored_query: (i) the parent-row Swap for Post.postorder, which composes row, Stack.dead, PacketQ.graph_swap and read_profile entrywise with the output profile b v D = Σ_i Weights_v i · signal (v,D) (d_v i). This needs, per live row, Oracle for e.row v, the floor hQ (stored_floor) and PacketQ's rational-weight, buffer and Minimizes premises. The outputs depend on the row's exterior through the picker, so frame-independence given the true unsigned column (SpineRoute (C)) must be shown before b can serve as a fixed next-level catalogue. (ii) Assembling these outputs into the next-level Pool/pick/buf and proving Catalogue ∧ Packaged by shape induction. (iii) Child Hybrids at all pushed frames (Route.siblings), the top identification mean = full (start p) (Stack.parent s) Kids, padding to uniform R, the γ link and the bound on R · rowCost. That premise remains satisfiable by R = 0, est = mean. Classical decidability is proof scaffolding only. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-mix (sha256 731a22f4...); rechecked here.
-/

noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Mix
open AncestorMask WeightedMultigraph Retain Device Siblings Bundle Station
open Post Proposal PortEvents WalkNorm PathMarks Stack

variable {V E ι Z : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype ι] [DecidableEq ι] [Fintype Z] {n m : ℕ} {ξ : ℝ}

def profile (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (w : E → ℝ)
    (p : V → ι → ℝ) (d : V → ι → Retain.Tree E) (x : V) (D : Finset V) : ℝ :=
  ∑ i, p x i * signal H ord w (x,D) (d x i)

def against (O : Positive.Exterior Z V) (x : V) (f : Profile V) : ℝ :=
  ∑ a, O.π a * O.outside a * f x (O.blocked a)

theorem profile_bound (H : WeightedMultigraph V E) (ord : V → Finset E → List V)
    (w : E → ℝ) (hw : ∀ e, |H.t e| ≤ w e)
    (p : V → ι → ℝ) (d : V → ι → Retain.Tree E)
    (nn : ∀ x i, 0 ≤ p x i) (sub : ∀ x, ∑ i, p x i ≤ 1) :
    UnitBound (profile H ord w p d) := by
  intro x D
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (sub x))
  intro i _
  rw [abs_mul, abs_of_nonneg (nn x i)]
  exact mul_le_of_le_one_right (nn x i) (abs_signal H ord w hw _ _)

variable {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / dR Δ)
  (s : PlaneShape) (B : ℕ)
  (z : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table z s v) (S v))
  (P : Micro.Pool (arity s) (V × Fin Δ) ι)
  (pick : Fin (arity s) → (V × Fin Δ) → ι → Retain.Tree (XEdge V E Δ))
  (O : Positive.Exterior Z (V × Fin Δ))

local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "Port" => V × Fin Δ
local notation "NP" => Fintype.card (V × Fin Δ)
local notation "Sym" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "Den" => density G pf ps U x rank hΔ hinj s B z S hv
local notation "Cat" => Catalogue (ξ := ξ) G pf ps U rank s B z P pick
local notation "Loc" => Stack.locations G pf ps x s B
local notation "Y" => parent G pf ps U rank hΔ hinj ht s B z S hv
local notation "Mixture" => (fun j => profile X A wEnv (Micro.Pool.prob P j) (pick j))
local notation "Read" => treeValue G pf ps x rank O
local notation "Moment" => momentAt G pf ps U x rank hΔ hinj ht s B z S hv P pick O
local notation "Q" => rowIntegral G pf ps U x rank hΔ hinj s B z

theorem read_signal (T : Retain.Tree (XEdge V E Δ)) :
    Read T = ∑ a, O.π a * O.outside a * signal X A wEnv (x,O.blocked a) T := by
  rw [treeValue,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem read_profile (p : Port → ι → ℝ) (d : Port → ι → Retain.Tree (XEdge V E Δ)) :
    against O x (profile X A wEnv p d) = ∑ i, p x i * Read (d x i) := by
  unfold against profile
  simp_rw [read_signal G pf ps x rank O, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

section OneWord

variable (q : Fin (n+1) → Lift.Symbol (Option (XDart V E Δ)) (arity s) B)
local notation "R" => Micro.rowSites G pf ps x s B 0 n q
local notation "idx" => Micro.select (m := arity s) R
local notation "Dec" => fun k => unpackTree (B := B) G pf ps x s pick
    (Micro.pack q (Micro.install idx k))

theorem average (hr : Function.Injective rank) (hc : Cat)
    (hq : Den q ≠ 0) (D : Finset Port) :
    (∑ k, Micro.childMass P R k * signal X A wEnv (x,D) (Dec k)) =
      Stack.payoff G pf ps x s B Mixture D q := by
  unfold Stack.payoff
  simp only [profile]
  rw [Fintype.prod_sum (κ := fun _ : Fin (arity s) => ι), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [prod_mul_distrib]
  have he : Micro.childMass P R k = ∏ j, P.prob j (Loc q j).1 (k j) := by
    unfold Micro.childMass
    refine prod_congr rfl fun j _ => ?_
    rw [Install.label G pf ps U x rank hΔ hinj s B z S hv q hq j]
  rw [← he]
  by_cases hk : Micro.childMass P R k = 0
  · rw [hk, zero_mul, zero_mul, mul_zero]
  · rw [Install.point G pf ps U x rank hΔ hinj s B z S hv P pick q k hr hc hq hk, mul_left_comm]

theorem average_read (hr : Function.Injective rank) (hc : Cat) (hq : Den q ≠ 0) :
    (∑ k, Micro.childMass P R k * Read (Dec k)) =
      ∑ a, O.π a * O.outside a * Stack.payoff G pf ps x s B Mixture (O.blocked a) q := by
  simp_rw [read_signal G pf ps x rank O, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← average G pf ps U x rank hΔ hinj s B z S hv P pick q hr hc hq, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end OneWord

/-- Fixed-length expansion, summing the common exterior only after the
pointwise current-child identity. -/
theorem slice (hr : Function.Injective rank) (hc : Cat) (n : ℕ) :
    Moment n =
      ∑ a, O.π a * O.outside a * ∑ q : Fin (n+1) → Sym,
        Den q * Stack.payoff G pf ps x s B Mixture (O.blocked a) q := by
  rw [moment_expansion G pf ps U x rank hΔ hinj ht s B z S hv P pick O hc]
  conv_rhs =>
    arg 2
    ext a
    rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_assoc]
  by_cases hq : Den q = 0
  · unfold density at hq
    simp only [density, hq,zero_mul,mul_zero,sum_const_zero]
  rw [average_read G pf ps U x rank hΔ hinj s B z S hv P pick O q hr hc hq, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Identification of the exact old side of Bundle.graph_swap. There is
no normalization per outer vertex of the frame or per length class. -/
theorem row (hr : Function.Injective rank) (hc : Cat) (hx : 0 < z s x) :
    against O x (atEntry Y Mixture) =
      (∑ i : Fin NP, Moment i.val) / ∑ i : Fin NP, Q i.val := by
  unfold against
  simp_rw [Stack.active G pf ps U x rank hΔ hinj ht s B z S hv hx,
    ← mul_div_assoc, ← sum_div]
  refine congrArg (fun t : ℝ => t / ∑ i : Fin NP, Q i.val) ?_
  simp_rw [slice G pf ps U x rank hΔ hinj ht s B z S hv P pick O hr hc, mul_sum]
  rw [sum_comm]

end CriticalCounting.Ising.Spine.Mix
