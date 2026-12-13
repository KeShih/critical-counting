import CriticalCounting.Ising.SpineStored
import CriticalCounting.Ising.SpineAnalytic

/-!
# Accuracy of the stored denominator table at every shape

The only auxiliary real object in the induction is Tstar for the doubled
parameter. It certifies the output; the stored algorithm does not take
it as input. Input protection is inactive on every immediate child,
the write itself is never clamped, and the actual summed denominator
is bounded below whenever the stored row is positive.

Integration notes (review). `certified` proves, by strong induction on nodes and at every shape and site, that the SpineStored table Z₀ satisfies:
- the child clamp is inactive;
- 0 ≤ Z₀ ≤ Tstar(2ξ);
- Down: Z₀ ≤ pre(capLaw Z₀);
- the absolute rounding bound pre − Z₀ ≤ 2^-B;
- the floor 2^-(B+1)/max(1,3dξ2^B) ≤ Σ_n rowIntegral on positive rows.
The hypotheses are ξ ∈ ℚ, 0 < ξ, 2ξ·C_Δ ≤ 1/64, Δ ≥ 3, injective rank and covering dom. Tstar is used only in the proof. `stored_down` and `stored_error` discharge premises hd and hr of SpineAnalytic.canonical_analytic for z := Z₀, and `stored_query` is canonical_analytic with them removed. This closes open item (ii) of SpineLayer/SpineAnalytic and SpinePool's 'no corollary turns kept_cap into Down' for this concrete table, and composes rowIntegral/canonical_kept into the coefficient bound through the row oracle. Still open: item (iii), Pool.Hybrid for every positive row of layer k. R = 0 and est = mean still satisfy it, so stored_query is an exact-signed-mean statement with a computed rounded denominator table. Also open: linking `stored_floor` to the γ of Pool.Hybrid/pool_change or to SpineScalar's floor, real (non-rational) ξ, and the parameter premises. `record_balance` is a list-length identity, not a storage or running-time statement. This project has no cost model. The notes in SpineLayer, SpineAnalytic and SpinePool that describe item (ii) as unconstructed are now stale.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-certified (sha256 3983094f...); rechecked here.
-/

set_option linter.unusedSectionVars false
open Finset PowerSeries
namespace CriticalCounting.Ising.Spine.Physical.Rational
open WeightedMultigraph AncestorMask PlaneShape Device Proposal WalkNorm
open PortEvents Retain

theorem scale_le_one {Δ : ℕ} {x : ℝ} (h3 : 3 ≤ Δ) (hx : 0 < x)
    (hs : 2*x*constWalk Δ ≤ 1/64) : x ≤ 1 := by
  have hd : 1 ≤ dR Δ := by
    unfold dR
    exact_mod_cast (show 1 ≤ Δ-1 by omega)
  have hd0 := zero_le_one.trans hd
  have hb := constB_nonneg h3
  have hw : 1 ≤ constWalk Δ := by
    unfold constWalk
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (show 1 ≤ 3 * dR Δ by linarith only [hd]).trans ?_
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hb)
  have hl := le_mul_of_one_le_right (by positivity : 0 ≤ 2*x) hw
  linarith only [hl, hs]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (B : ℕ) (ξ : ℚ)
  (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1))
  (dom : List (V × Fin Δ)) (cover : ∀ x, x ∈ dom)
  (hrank : Function.Injective rank) (h3 : 3 ≤ Δ)
  (hξ : 0 < (ξ:ℝ)) (hsmall : 2 * (ξ:ℝ) * constWalk Δ ≤ 1/64)

local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "nP" => Fintype.card (V × Fin Δ)
local notation "W₀" => storedKids G pf ps U rank hΔ hinj B ξ e dom
local notation "Z₀" => masses G pf ps U rank hΔ hinj B ξ e dom
local notation "Q₀" => readout G pf ps U rank hΔ hinj B ξ e dom
local notation "L₀" => capLaw A Z₀ wEnv (ξ:ℝ) B
local notation "T₀" => Stability.Tstar G pf ps U (2 * (ξ:ℝ))

/-- The node and its direct child subtrees account for exactly one
vertex-list entry per order position per occurrence. This accounting
does not deduplicate equal shapes or posit constant-time list indexing. -/
theorem record_balance (s : PlaneShape) :
    (bottom G pf ps U rank hΔ hinj B ξ e dom s).length +
      ((tops s).map fun a => (a.nodes + 1) * dom.length).sum =
      (s.nodes + 1) * dom.length := by
  rw [bottom_length, List.sum_map_mul_right (tops s) (fun a => a.nodes+1) dom.length,
    nodes_eq_tops, Nat.add_mul, one_mul, Nat.add_comm]

theorem protect_inactive {T : V × Fin Δ → ℝ}
    (ht : ∀ v, 0 ≤ T v ∧ T v ≤ 1/8) (s : PlaneShape)
    (hl : ∀ a : PlaneShape, a.nodes < s.nodes → ∀ v, 0 ≤ Z₀ a v ∧ Z₀ a v ≤ T v) :
    safe (W₀ s) = W₀ s := by
  apply safe_same
  intro a v
  have h := hl a.val (nodes_lt_of_mem_tops a.property) v
  have hn : 0 ≤ (W₀ s a v : ℝ) := h.1
  have he : (W₀ s a v : ℝ) ≤ ((1/8 : ℚ):ℝ) := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact h.2.trans (ht v).2
  exact ⟨Rat.cast_nonneg.mp hn, Rat.cast_le.mp he⟩

theorem protected_read_error (hξ1 : (ξ:ℝ) ≤ 1)
    (s : PlaneShape) (h : safe (W₀ s) = W₀ s) (p : V × Fin Δ) (i : Fin nP) :
    |(Q₀ s p i : ℝ) - rowIntegral G pf ps U p rank hΔ hinj s B Z₀ i.val| ≤
      (1/2^(B+1)) / ((2:ℝ) * nP * max 1 (3 * dR Δ * (ξ:ℝ) * 2^B)) := by
  refine sampled_supported G pf ps U p rank hΔ hinj s B (safe (W₀ s))
    (safe_bounded _) e (z := Z₀) ?_ hξ1 i
  intro a v
  exact congrArg (fun f : ChildData (V × Fin Δ) s => (f a v : ℝ)) h

include cover hrank h3 hξ hsmall in
theorem certified :
    ∀ s : PlaneShape, safe (W₀ s) = W₀ s ∧ ∀ p,
      (0 ≤ Z₀ s p ∧ Z₀ s p ≤ T₀ p) ∧
      Z₀ s p ≤ pre X A U L₀ Z₀ s p ∧
      pre X A U L₀ Z₀ s p - Z₀ s p ≤ 1/2^B ∧
      (0 < Z₀ s p → (1/2^(B+1)) / max 1 (3 * dR Δ * (ξ:ℝ) * 2^B) ≤
        ∑ n : Fin nP, rowIntegral G pf ps U p rank hΔ hinj s B Z₀ n.val) := by
  have hS := (canonical_stability G pf ps U rank hΔ hinj hrank h3 hξ.le
    (by linarith only [hsmall])).1
  have ht : ∀ v, 0 ≤ T₀ v ∧ T₀ v < 1 := fun v => ⟨(hS.1 v).1, by linarith [(hS.1 v).2]⟩
  have hw : ∀ f : (V × Fin (Δ-1)) ⊕ E, 0 ≤ wEnv f := by
    rintro (q | f)
    · exact zero_le_one
    · exact div_nonneg zero_le_one (dR_pos hΔ).le
  have h0 := masses_nonneg G pf ps U rank hΔ hinj B ξ e dom cover
  have hξ1 := scale_le_one h3 hξ hsmall
  intro s
  induction h : s.nodes using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    have hl : ∀ a : PlaneShape, a.nodes < s.nodes → ∀ v, 0 ≤ Z₀ a v ∧ Z₀ a v ≤ T₀ v :=
      fun a ha v => ((ih a.nodes (h ▸ ha) a rfl).2 v).1
    have hv := table_valid_strict hS.1 s hl
    have hsafe := protect_inactive G pf ps U rank hΔ hinj B ξ e dom hS.1 s hl
    refine ⟨hsafe, fun p => ?_⟩
    have hN : 0 < nP := Fintype.card_pos_iff.mpr ⟨p⟩
    have he := canonical_kept G pf ps U p rank hΔ hinj (B := B) hrank hN hξ
      (by positivity : (0:ℝ) < 1/2^(B+1)) hv
      (fun i => (Q₀ s p i : ℝ))
      (protected_read_error G pf ps U rank hΔ hinj B ξ e dom hξ1 s hsafe p)
      (masses_write G pf ps U rank hΔ hinj B ξ e dom cover s p)
    have hub : Z₀ s p ≤ T₀ p := by
      refine he.2.1.trans ((cap_pre_le hw hξ.le s p hv).trans ?_)
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hξ.le) (hS.2 p)
      unfold compHat
      refine sum_le_sum fun C _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun f _ => hw f)
      simpa only [one_pow, one_mul] using
        place_le_invProd ht (ξ := 1) zero_le_one h0 s
          (fun a ha v => by simpa only [one_pow,one_mul] using (hl a ha v).2) (A p C)
    refine ⟨⟨he.1, hub⟩, he.2.1, he.2.2.1.trans_eq ?_, he.2.2.2⟩
    rw [pow_succ]
    field_simp

include cover hrank h3 hξ hsmall in
theorem stored_down : Down X A U L₀ Z₀ := by
  have hc := certified G pf ps U rank hΔ hinj B ξ e dom cover hrank h3 hξ hsmall
  exact fun s p => ⟨((hc s).2 p).1.1, ((hc s).2 p).2.1⟩

include cover hrank h3 hξ hsmall in
theorem stored_error (s : PlaneShape) (p : V × Fin Δ) :
    pre X A U L₀ Z₀ s p - Z₀ s p ≤ 1 / 2^B :=
  ((certified G pf ps U rank hΔ hinj B ξ e dom cover hrank h3 hξ hsmall s).2 p).2.2.1

include cover hrank h3 hξ hsmall in
theorem stored_floor (s : PlaneShape) (p : V × Fin Δ) (hp : 0 < Z₀ s p) :
    (1/2^(B+1)) / max 1 (3 * dR Δ * (ξ:ℝ) * 2^B) ≤
      ∑ n : Fin nP, rowIntegral G pf ps U p rank hΔ hinj s B Z₀ n.val :=
  ((certified G pf ps U rank hΔ hinj B ξ e dom cover hrank h3 hξ hsmall s).2 p).2.2.2 hp

include cover hrank h3 hξ hsmall in
/-- The only remaining numerical comparison here is the hybrid estimate
of the signed mean. The positive denominator table is constructed above. -/
theorem stored_query (p : V × Fin Δ) {k M L R : ℕ} {η ζ γ : ℝ}
    (hη : 0 < η) (ht : ∀ f, |G.t f| ≤ 1 / dR Δ) (hp : p ∈ U)
    (hB : RetainedBudget.bits (k+1) nP (ξ:ℝ) η ≤ B)
    (est : PlaneShape → ℝ) (hm : 0 < M) (hζ : 0 ≤ ζ) (hγ : 0 < γ)
    (hs : 2 * (nP * Pool.cost L M ζ) ≤ γ)
    (hR : R * Pool.rowCost nP M L ζ γ ≤ devTape (k+1) (ξ:ℝ) η)
    (hy : ∀ s ∈ layer k, 0 < Z₀ s p →
      Pool.Hybrid nP M L R ζ γ (mean X A U L₀ Z₀ wEnv s p) (est s)) :
    |query Z₀ (ξ:ℝ) est p k - coeff (k+1) ((X).Bser U p)| ≤ η := by
  exact canonical_analytic G pf ps U p rank hΔ hinj hrank h3 hξ hη hsmall ht
    (stored_down G pf ps U rank hΔ hinj B ξ e dom cover hrank h3 hξ hsmall)
    (fun s _ x => stored_error G pf ps U rank hΔ hinj B ξ e dom cover hrank h3 hξ hsmall s x)
    hp hB est hm hζ hγ hs hR hy

end CriticalCounting.Ising.Spine.Physical.Rational
