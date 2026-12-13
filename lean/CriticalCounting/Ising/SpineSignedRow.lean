import CriticalCounting.Ising.PortEvents.PolymerSums
import CriticalCounting.Ising.SpineStation
/-!
# The signed one-component numerator with locally normalized child laws

`component_slice` restores a fixed batch allocation. Here the mass it launches is
combined with actual child laws, including zero child rows. At an active root the
normalization used is the root pre-mass, once, after all lengths have been pooled.

The descendant sum is an exact specification of the hybrid before compression.
It is not asserted to be polynomial-time enumerable. The root tape uses exact
fixed lengths with the return at the last position, and no bit after that return.

Integration notes (review). Scope (review). `pooled_mean` is an exact identity, not an estimator. Under the hypotheses `Down`/`Capped` produced by `canonical_kept` and `capLaw_capped`, with `0 < b s p` and injective `rank`, it rewrites the Tape-2 target `Retain.mean` as one ratio: the signed root integrals summed over lengths (`signedIntegral` with readout `suffix`), divided once by the summed unblocked row integrals. `Q` is free except for its total. `Q n := rowIntegral … s B b n` satisfies `hQ` by `canonical_raw`, and no per-length identity is claimed. The normalizer is the root pre-mass. The thinning factor `b/pre` cancels, so the value of `b` matters only through `b > 0` and the child tables. The readout `suffix` sums exactly over all unmasked descendant forests, using exact child laws `law` (`childLaw`). It is the uncompressed specification of the spine route's root numerator, not its compressed-list or frozen-exterior form. The counter-capped bit law is integrated analytically inside `paid`/`Batch.proposal`, and `Raw.tape` carries only the fixed-length dart chain with its acceptance factors. The tape inherits FiniteTape's deviations from §1.4 of the paper: one atom per length `1..|Ṽ|`, summed; decoding of every position; a rank-based `Forward` direction. Not proved here: any bound of the signed integrand by the denominator integrand; a lower bound on `ΣQ` (see `canonical_kept`); any ratio-estimation error; and the accuracy premise of `Retain.query_error` or the `Pool.Hybrid` premise of `cap_query_accurate`. This file makes no cost, size, bit or runtime statement, and the project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-signed-row (sha256 4d12619f...); rechecked here.
-/

noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.SignedRow
open AncestorMask Retain Proposal Station

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

section Generic

variable {H : WeightedMultigraph V E} {ord : V → Finset E → List V} {W : Finset V}
   {b : PlaneShape → V → ℝ} {L : Local V E} {w : E → ℝ} {ξ : ℝ} {B : ℕ}
   {x : V} {s : PlaneShape} {T : Retain.Tree E}

theorem launch_shift (b : PlaneShape → V → ℝ) (a t : PlaneShape)
    (vs : List V) (rs : List ℕ) (i : ℕ) :
    launchMass (table b (.branch a t)) vs rs (i+1) = launchMass (table b t) vs rs i := by
  induction vs generalizing rs i with
  | nil => rfl
  | cons v vs ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      have hw : Batch.weight (table b (.branch a t) v) (i+1) r = Batch.weight (table b t v) i r := by
        unfold Batch.weight
        refine prod_congr rfl fun j _ => ?_
        rw [Nat.succ_add, table]
      rw [launchMass, launchMass, hw, show i+1+r = i+r+1 by omega, ih]

theorem launch_bump (b : PlaneShape → V → ℝ) (a t : PlaneShape)
    (v : V) (vs : List V) (rs : List ℕ) (hne : rs ≠ []) :
    launchMass (table b (.branch a t)) (v :: vs) (bump rs) 0 =
      b a v * launchMass (table b t) (v :: vs) rs 0 := by
  obtain ⟨r, u, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [bump, launchMass, launchMass, Nat.zero_add, Nat.zero_add, launch_shift]
  simp only [Batch.weight, Nat.zero_add, prod_range_succ', table]
  ring

/-- One factor for each direct child's *whole* normalized tree. -/
def childLaw (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (W : Finset V)
    (L : Local V E) (b : PlaneShape → V → ℝ) : List V → CycleForest E → ℝ
  | [], _ => 1
  | _ :: _, .nil => 1
  | _ :: vs, .skip F => childLaw H ord W L b vs F
  | v :: vs, .cons C K F =>
    law H ord W L b (PlaneShape.erase K) v ⟨C,K⟩ * childLaw H ord W L b (v :: vs) F

/-- Restoration uses b(child) · law(child) = tree(child), which is true even if
b(child)=0. There is no product of inverse lower bounds. -/
theorem restore (hd : Down H ord W L b) (hL : Capped L ξ w)
    {l : List V} {F : CycleForest E} (hu : Unmasked ord H W l F) :
    Retain.forest ord (retained H ord W L b) l F =
      launchMass (table b (PlaneShape.erase F)) l (batches F) 0 *
        childLaw H ord W L b l F := by
  induction F generalizing l with
  | nil =>
    cases l with
    | nil => simp [Retain.forest, launchMass, childLaw]
    | cons v vs => simp [Unmasked] at hu
  | skip F ih =>
    cases l with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      rw [Retain.forest, childLaw, PlaneShape.erase, batches, launchMass, ih hu]
      simp [Batch.weight]
  | cons C K F _ ih =>
    cases l with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      have hne : batches F ≠ [] := fun he => by
        have hlen := batches_length hu.2.2
        simp [he] at hlen
      have ht : (⟨C,K⟩ : Retain.Tree E) ∈ Device.candidates H ord W v (PlaneShape.erase K) :=
        (Device.mem_candidates H ord).mpr
          ⟨⟨hu.1, hu.2.1, (PlaneShape.nodes_erase K).symm⟩, rfl⟩
      rw [Retain.forest]
      change Retain.tree ord (retained H ord W L b) (PlaneShape.erase K) v ⟨C,K⟩ *
        Retain.forest ord (retained H ord W L b) (v :: vs) F = _
      rw [← (Retain.normalized hd hL _ _).2.2 _ ht, ih hu.2.2, childLaw, PlaneShape.erase, batches,
        launch_bump b _ _ v vs (batches F) hne]
      ring

/-- Restore the actual proposal on a positive root. No descendant must have
positive mass for this pointwise identity. -/
theorem paid_mass (hd : Down H ord W (capLaw ord b w ξ B) b)
    (hL : Capped (capLaw ord b w ξ B) ξ w)
    (hb : 0 < b s x) (hT : T ∈ Device.candidates H ord W x s) :
    pre H ord W (capLaw ord b w ξ B) b s x * law H ord W (capLaw ord b w ξ B) b s x T =
      (ξ * ∏ e ∈ T.1, w e) *
        (2^B * paid (arity s) B (table b s) (ord x T.1) (batches T.2) 0 0) *
        childLaw H ord W (capLaw ord b w ξ B) b (ord x T.1) T.2 := by
  have hc := (Device.mem_candidates H ord).mp hT
  have hp := hb.trans_le (hd s x).2
  let L₀ := capLaw ord b w ξ B
  calc
    _ = L₀ s x T.1 (batches T.2) * Retain.forest ord (retained H ord W L₀ b) (ord x T.1) T.2 := by
      dsimp only [L₀, law, Retain.tree, retained]
      field_simp
    _ = _ := by
      rw [restore hd hL hc.1.2.1, hc.2, ← mul_assoc, component_slice hT b w ξ B]

/-- The packet assembled from the actual ordered root slots and its child payload.
This definition does not select an orientation from an edge set. -/
def packet (ord : V → Finset E → List V) (s : PlaneShape) (x : V) (vs : List V)
    (F : CycleForest E) : List (Site V) :=
  entry x 0 s :: (sites 0 1 s 0 vs (batches F) ++ below ord 1 vs F)

theorem packet_eq (hT : T ∈ Device.candidates H ord W x s) :
    packet ord s x (ord x T.1) T.2 = program ord x T := by
  unfold packet program
  rw [← ((Device.mem_candidates H ord).mp hT).2]

def term (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (W : Finset V)
    (w : E → ℝ) (b : PlaneShape → V → ℝ) (ξ : ℝ) (B : ℕ)
    (s : PlaneShape) (x : V) (vs : List V) (F : CycleForest E) : ℝ :=
  paid (arity s) B (table b s) vs (batches F) 0 0 *
    childLaw H ord W (capLaw ord b w ξ B) b vs F *
    screen (packet ord s x vs F) * F.weight (fun e => H.t e / w e)

/-- The order sign is outside the entire row; the screen reinstates all strict
ancestor tests and the remaining root ratio is a pure per-edge product. -/
theorem paid_signed (hd : Down H ord W (capLaw ord b w ξ B) b)
    (hL : Capped (capLaw ord b w ξ B) ξ w)
    (hb : 0 < b s x) (hT : T ∈ Device.candidates H ord W x s) :
    pre H ord W (capLaw ord b w ξ B) b s x *
      (law H ord W (capLaw ord b w ξ B) b s x T * Device.obs H ord w x 0 T) =
      ξ * 2^B * ((∏ e ∈ T.1, w e) * ((∏ e ∈ T.1, H.t e / w e) *
        term H ord W w b ξ B s x (ord x T.1) T.2)) := by
  have hc := (Device.mem_candidates H ord).mp hT
  rw [← mul_assoc, paid_mass hd hL hb hT, screen_obs (x := x) (T := T) hc.1.2.1, term, packet_eq hT,
    Device.ratioW, pow_zero]
  ring

/-- A mathematical sum over prescribed child trees, not an enumeration algorithm. -/
def suffix (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (W : Finset V)
    (w : E → ℝ) (b : PlaneShape → V → ℝ) (ξ : ℝ) (B : ℕ)
    (s : PlaneShape) (x : V) (vs : List V) : ℝ :=
  ∑ F ∈ Device.unmaskedSet H ord W s vs, term H ord W w b ξ B s x vs F

theorem signed_pre (hd : Down H ord W (capLaw ord b w ξ B) b)
    (hL : Capped (capLaw ord b w ξ B) ξ w) (hb : 0 < b s x) :
    pre H ord W (capLaw ord b w ξ B) b s x *
      mean H ord W (capLaw ord b w ξ B) b w s x =
    ξ * 2^B * ∑ C ∈ H.polymersThrough x W, (∏ e ∈ C, w e) *
      ((∏ e ∈ C, H.t e / w e) * suffix H ord W w b ξ B s x (ord x C)) := by
  rw [mean, Device.candidates, sum_sigma, mul_sum, mul_sum]
  refine sum_congr rfl fun C hc => ?_
  rw [suffix, mul_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun F hF => ?_
  have hT : (⟨C,F⟩ : Retain.Tree E) ∈ Device.candidates H ord W x s := by
    rw [Device.candidates]
    exact mem_sigma.mpr ⟨hc,hF⟩
  exact paid_signed hd hL hb hT

end Generic

section Port

open PortEvents
variable {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (p : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))

local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "nP" => Fintype.card (V × Fin Δ)

/-- The root tape is exactly the positive-length path used by the unsigned pool.
No blocker is applied to the root proposal. Every signed root factor is unary. -/
def signedIntegral (g : List (V × Fin Δ) → ℝ) (n : ℕ) : ℝ :=
  (Raw.tape G pf ps U p hΔ hinj n).integral (fun q =>
    prodFactors (fun i : Fin ((n+1)*(n+1)+1) =>
      (Raw.checks G pf ps U p rank ∅ ∅ hΔ n i).toFactor) q *
    ((∏ j, Raw.signed G pf ps (q j)) * g (Polymer.slots G pf ps (Polymer.decoded q))))

theorem signed_raw (hr : Function.Injective rank) (g : List (V × Fin Δ) → ℝ) :
    3 * dR Δ * (∑ n : Fin nP, signedIntegral G pf ps U p rank hΔ hinj g n.val) =
    ∑ C ∈ (X).polymersThrough p U, (∏ e ∈ C, wEnv e) *
      ((∏ e ∈ C, (X).t e / wEnv e) * g (A p C)) := by
  let f := fun c : List (XDart V E Δ) =>
    (c.map (signedRatio G pf ps)).prod * g (Polymer.slots G pf ps c)
  have hword : ∀ n, 3 * dR Δ * signedIntegral G pf ps U p rank hΔ hinj g n =
      ∑ c ∈ Raw.wordsAt G pf ps U p rank ∅ ∅ n, wordWeight c * f c := by
    intro n
    apply Raw.integrate G pf ps U p hΔ hinj rank ∅ ∅ n
      (fun q => (∏ j, Raw.signed G pf ps (q j)) * g (Polymer.slots G pf ps (Polymer.decoded q))) f
    intro y
    dsimp only [f]
    rw [Polymer.decoded_encode, List.map_ofFn, Fin.prod_ofFn]
    rfl
  rw [← Polymer.sum_envelope G pf ps U p rank hinj hr
    (fun C vs => (∏ e ∈ C, (X).t e / wEnv e) * g vs)]
  rw [Fin.sum_univ_eq_sum_range (signedIntegral G pf ps U p rank hΔ hinj g), mul_sum]
  simp_rw [hword]
  rw [FiniteTape.sum_by_length G pf ps U p rank ∅ ∅ (fun c => wordWeight c * f c)]
  refine sum_congr rfl fun c hc => ?_
  have ho := ((FiniteTape.mem_allWords G pf ps U p rank ∅ ∅).mp hc).1
  have hw : signedRatio G pf ps =
      (fun d : XDart V E Δ => (X).t d.1 / wEnv d.1) := by
    funext d
    rw [signedRatio, w_eq_wEnv]
  dsimp only [f]
  rw [Polymer.prod_edges G pf ps ho (fun e => (X).t e / wEnv e), hw]

variable {s : PlaneShape} {B : ℕ} {b : PlaneShape → (V × Fin Δ) → ℝ} {ξ : ℝ}

/-- Exact root numerator for the signed retained law. Child laws are integrated
mathematically; no inverse child mass multiplies the error at the parent. -/
theorem numerator (hr : Function.Injective rank)
    (hd : Down X A U (capLaw A b wEnv ξ B) b)
    (hL : Capped (capLaw A b wEnv ξ B) ξ wEnv) (hb : 0 < b s p) :
    pre X A U (capLaw A b wEnv ξ B) b s p *
      mean X A U (capLaw A b wEnv ξ B) b wEnv s p =
    ξ * 2^B * (3 * dR Δ * ∑ n : Fin nP,
      signedIntegral G pf ps U p rank hΔ hinj (suffix X A U wEnv b ξ B s p) n.val) := by
  rw [signed_raw G pf ps U p rank hΔ hinj hr, signed_pre hd hL hb]

/-- Use the same denominator identity as Pool.kept_cap (supplied by canonical_raw).
Only the *total* Q needs to be positive, never a length-conditioned denominator. -/
theorem pooled_mean (hr : Function.Injective rank)
    (hd : Down X A U (capLaw A b wEnv ξ B) b)
    (hL : Capped (capLaw A b wEnv ξ B) ξ wEnv) (hb : 0 < b s p)
    (hξ : 0 < ξ) (Q : Fin nP → ℝ)
    (hQ : 3 * dR Δ * (∑ n, Q n) =
      ∑ C ∈ (X).polymersThrough p U, (∏ e ∈ C, wEnv e) *
        Batch.proposal (arity s) B (table b s) (doneCount (arity s)) (A p C)) :
    0 < ∑ n, Q n ∧
    (∑ n : Fin nP, signedIntegral G pf ps U p rank hΔ hinj
      (suffix X A U wEnv b ξ B s p) n.val) / (∑ n, Q n) =
        mean X A U (capLaw A b wEnv ξ B) b wEnv s p := by
  have hpre : pre X A U (capLaw A b wEnv ξ B) b s p =
      ξ * 2^B * (3 * dR Δ * ∑ n, Q n) := by
    rw [pre_proposal, hQ, mul_sum]
    exact sum_congr rfl fun C _ => by ring
  have hp := hb.trans_le (hd s p).2
  have hdR := dR_pos hΔ
  have hscale : 0 < ξ * (2:ℝ)^B * (3 * dR Δ) := by positivity
  have hn := numerator G pf ps U p rank hΔ hinj hr hd hL hb
  rw [hpre, ← mul_assoc] at hp
  have hsum := (mul_pos_iff_of_pos_left hscale).mp hp
  refine ⟨hsum, (div_eq_iff hsum.ne').mpr ?_⟩
  apply mul_left_cancel₀ hscale.ne'
  rw [hpre] at hn
  calc
    _ = ξ * 2^B * (3 * dR Δ * ∑ n : Fin nP,
        signedIntegral G pf ps U p rank hΔ hinj (suffix X A U wEnv b ξ B s p) n.val) :=
      mul_assoc _ _ _
    _ = _ := by rw [← hn]; ring

end Port

end CriticalCounting.Ising.Spine.SignedRow

