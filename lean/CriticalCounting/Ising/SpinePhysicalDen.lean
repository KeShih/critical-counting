import CriticalCounting.Ising.SpinePhysical
import CriticalCounting.Ising.PortEvents.Denominators
import CriticalCounting.Integration.Tapes.ScaledInput

/-!
# Explicit source-row denominators for the joint physical tape

Suppose D clears each child mass and put P = D^m. Every admissible batch
monomial and hence each batch row is cleared by P. Its scaled row numerator
N_{v,i} lies in [P,2P]. Offers are cleared by that numerator; increments by P.
A common denominator uses just one N per vertex/child index, not per tape,
parent, bit counter or possible word.

Integration notes (review). Scope (review 2026-12-13). Let D clear every child mass at Device.tops s (hb) and assume Batch.Valid (hv). Then every batch monomial, row, offer and Bernoulli increment of the lifted physical chain is cleared at the a priori scale common D m z = (∏_{(port,i)} N_{port,i})·D^m. Here N = rowNum = row·D^m ∈ [D^m, 2D^m] exactly, the product runs over all |V×Fin Δ|·(m+1) pairs, and common ≤ (2D^m)^{|V|(m+1)}·D^m (common_bound). The scale is independent of B and of the tape length n. Kernel entries of Physical.chain are cleared by kernelDen Δ · common, unsigned gates by factorDen Δ (2^B), and the signedChecks gates (those of Physical.numerator) by factorDen Δ (D_edge·2^B) with a separate D_edge. atom_input then gives Nonempty (Compact.DP.Input) for the classical Physical.atom at these scales. Caveats. (i) No statement assumes 0 < D. For D = 0 and m ≥ 1, Clears 0 is trivially true and the scale is 0, so chain_clear/atom_input hold vacuously. They are informative only for D > 0, which common_pos supplies. (ii) atom_input is existential (choice) and concerns Physical.atom with the noncomputable code Fintype.equivFinOfCardEq. A constructed integer Input at the same scale (SpineScales.startScale_eq) is SpineRowOracle.mixInput, for the computably coded mixAtom. (iii) rowNum is a floor of a real; its computable form is SpineScales.numQ. (iv) The signed readout of Physical.numerator is not cleared, and no signed Atom or Input exists. (v) hb and hv are assumed. With rational children, SpineScales.child_clears supplies hb with D = childDen, and SpineRowOracle.look_valid supplies hv from 0 ≤ w ≤ 1/8. No denominator propagation across levels, bit-size or cost statement is made, and the project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-physical-den (sha256 3821ba7e...; 18 #print lines removed); rechecked here.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.PhysicalDen

open Proposal Batch Retain Moves PathMarks PortEvents Denominators

variable {V : Type*} {m B D P : ℕ}

theorem mul_clear {x y : ℝ} (hx : Clears D x) (hy : Clears P y) :
    Clears (D*P) (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a*b, ?_⟩
  rw [Int.cast_mul, Nat.cast_mul, ← ha, ← hb]
  ring

theorem basis_clear {w : ℕ → ℝ} (hw : ∀ j, Clears D (w j)) (i r : ℕ) :
    Clears (D^r) (Batch.weight w i r) := by
  unfold Batch.weight
  induction r with
  | zero => simp only [range_zero, prod_empty]; exact clears_one _
  | succ r ih =>
    rw [prod_range_succ, pow_succ]
    exact mul_clear ih (hw _)

theorem total_clear {w : ℕ → ℝ} (hw : ∀ j, Clears D (w j)) (m i : ℕ) :
    Clears (D^m) (Batch.row m w i) := by
  rw [Batch.row, ← Fin.sum_univ_eq_sum_range (Batch.weight w i)]
  refine clears_sum _ fun r => clears_dvd (basis_clear hw i r.val) (pow_dvd_pow D ?_)
  exact (Nat.le_of_lt_succ r.isLt).trans (Nat.sub_le _ _)

def rowNum (D m : ℕ) (w : ℕ → ℝ) (i : ℕ) : ℕ :=
  ⌊Batch.row m w i * ((D^m : ℕ) : ℝ)⌋₊

theorem rowNum_cast {w : ℕ → ℝ} {t : ℝ} (hw : ∀ j, Clears D (w j))
    (hv : Valid w t) (m i : ℕ) :
    (rowNum D m w i : ℝ) = Batch.row m w i * ((D^m : ℕ) : ℝ) := by
  obtain ⟨k,hk⟩ := total_clear hw m i
  have hkr : 0 ≤ (k : ℝ) := by
    rw [← hk]
    exact mul_nonneg (zero_le_one.trans (hv.bounds m i).1) (Nat.cast_nonneg _)
  have hp : 0 ≤ k := by exact_mod_cast hkr
  have he : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp
  rw [rowNum, hk, ← he, Nat.floor_natCast]

theorem rowNum_bounds {w : ℕ → ℝ} {t : ℝ} (hw : ∀ j, Clears D (w j))
    (hv : Valid w t) (m i : ℕ) :
    D^m ≤ rowNum D m w i ∧ rowNum D m w i ≤ 2*D^m := by
  have hp := Nat.cast_nonneg (α := ℝ) (D^m)
  have lo := mul_le_mul_of_nonneg_right (hv.bounds m i).1 hp
  have hi := mul_le_mul_of_nonneg_right (hv.bounds m i).2.1 hp
  rw [← rowNum_cast hw hv m i, one_mul] at lo
  rw [← rowNum_cast hw hv m i] at hi
  constructor
  · exact_mod_cast lo
  · exact_mod_cast hi

theorem offer_clear {w : ℕ → ℝ} {t : ℝ} (hw : ∀ j, Clears D (w j))
    (hv : Valid w t) (i : ℕ) (r : Fin (m+1)) :
    Clears (rowNum D m w i) (offer m w i r.val) := by
  obtain ⟨a,ha⟩ := clears_dvd (basis_clear hw i r.val)
    (pow_dvd_pow D (Nat.le_of_lt_succ r.isLt))
  have hr : Batch.row m w i ≠ 0 := (zero_lt_one.trans_le (hv.bounds m i).1).ne'
  refine ⟨a, ?_⟩
  rw [offer, rowNum_cast hw hv m i, ← mul_assoc, div_mul_cancel₀ _ hr, ha]

def common [Fintype V] (D m : ℕ) (z : V → ℕ → ℝ) : ℕ :=
  (∏ p : V × Fin (m+1), rowNum D m (z p.1) p.2.val) * D^m

section Common

variable [Fintype V] {z : V → ℕ → ℝ} {t : V → ℝ}
  (hz : ∀ v j, Clears D (z v j)) (hv : ∀ v, Valid (z v) (t v))

include hz hv in
theorem common_pos (hD : 0 < D) (m : ℕ) : 0 < common D m z := by
  refine Nat.mul_pos (prod_pos fun p _ => ?_) (pow_pos hD _)
  exact (pow_pos hD m).trans_le (rowNum_bounds (hz p.1) (hv p.1) m p.2.val).1

include hz hv in
theorem common_bound (m : ℕ) :
    common D m z ≤ (2*D^m)^(Fintype.card V * (m+1)) * D^m := by
  unfold common
  apply Nat.mul_le_mul_right
  calc
    _ ≤ ∏ _p : V × Fin (m+1), 2*D^m := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p _
      exact (rowNum_bounds (hz p.1) (hv p.1) m p.2.val).2
    _ = _ := by rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin]

include hz hv in
theorem draw_clear (v : V) (q : State m B) (a : Move m) :
    Clears (common D m z) (draw (z v) q a) := by
  rcases q with _ | ⟨i,h⟩
  · rw [draw]
    split_ifs
    · exact clears_one _
    · exact clears_zero _
  · obtain ⟨r,u⟩ := a
    rw [draw]
    by_cases hr : i.val + r.val ≤ m
    · rw [if_pos hr]
      let f : V × Fin (m+1) → ℕ := fun p => rowNum D m (z p.1) p.2.val
      have hm := Finset.dvd_prod_of_mem f (mem_univ (v,i))
      have hd := mul_dvd_mul_right hm (D^m)
      have hc := total_clear (hz v) m i.val
      have ht : Clears (D^m) 2 := by
        simpa using clears_nat_mul (clears_one (D^m)) 2
      have hbit : Clears (D^m)
          (if u then Batch.row m (z v) i.val - 1 else 2 - Batch.row m (z v) i.val) := by
        split_ifs
        · exact clears_sub hc (clears_one _)
        · exact clears_sub ht hc
      exact clears_dvd (mul_clear (offer_clear (hz v) (hv v) i.val r) hbit) hd
    · rw [if_neg hr]
      exact clears_zero _

include hz hv in
theorem tick_clear (v : Option V) (q : State m B) (a : Mark m B) :
    Clears (common D m z) (tick z v q a) := by
  cases v with
  | none =>
    rw [tick]
    split_ifs
    · exact clears_one _
    · exact clears_zero _
  | some v =>
    rw [tick, kernel]
    split_ifs
    · exact draw_clear hz hv v q a.2
    · exact clears_zero _

end Common

theorem terminal_clear (q : State m B) : Clears (2^B) (terminal q) := by
  rcases q with _ | ⟨i,h⟩
  · exact clears_zero _
  · rw [terminal, doneCount]
    split_ifs
    · rw [mul_one]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (clears_frac (2^h.val) (show 0 < (2^B:ℕ) by positivity) (dvd_refl _))
    · rw [mul_zero]
      exact clears_zero _

theorem table_clear [Fintype V] [DecidableEq V] (b : PlaneShape → V → ℝ) (s : PlaneShape)
    (hb : ∀ a ∈ Device.tops s, ∀ v, Clears D (b a v))
    (v : V) (j : ℕ) : Clears D (table b s v j) := by
  rcases table_source b s v j with h | ⟨a,ha,h⟩
  · rw [h]
    exact clears_zero _
  · rw [h]
    exact hb a ha v

section Graph
variable {E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (b : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table b s v) (S v))

local notation "Letter" => Option (XDart V E Δ)
local notation "M" => Lift.Symbol Letter (arity s) B
local notation "C" => Fin (Physical.size V E Δ (arity s) B - 1 + 1)

theorem chain_clear (hb : ∀ a ∈ Device.tops s, ∀ v, Clears D (b a v))
    (n : ℕ) (i : Fin (n+1)) (p : Option M) (a : M) :
    Clears (kernelDen Δ * common D (arity s) (table b s))
      ((Physical.chain G pf ps U x hΔ hinj s B b S hv n).κ i p a) := by
  unfold Physical.chain Lift.chain
  change Clears _ (Raw.row G pf ps U x (p.map Prod.fst) a.1 *
    tick (table b s) (if i.val = n then none else Physical.tag G pf ps a.1)
      (Lift.incoming p) a.2)
  exact mul_clear (row_clears G pf ps U x hΔ _ _) (tick_clear (table_clear b s hb) hv _ _ _)

theorem gate_clear (n : ℕ) (i : Fin ((n+1)*(n+1)+1+1)) (a c : M) :
    Clears (factorDen Δ (2^B)) ((Lift.gates
      (Raw.checks G pf ps U x rank ∅ ∅ hΔ n) (arity s) B i).φ a c) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Lift.gates, Fin.cons_zero]
    exact clears_dvd (terminal_clear a.2.1) (dvd_mul_left _ _)
  · rw [Lift.gates, Fin.cons_succ]
    exact checks_clears G pf ps U x hΔ rank ∅ ∅ n j a.1 c.1

theorem signed_gate_clear (hE : ∀ e, Clears D (G.t e))
    (ht : ∀ e, |G.t e| ≤ 1 / dR Δ) (n : ℕ)
    (i : Fin ((n+1)*(n+1)+1+(n+1)+1)) (a c : M) :
    Clears (factorDen Δ (D * 2^B)) ((Lift.gates
      (FiniteTape.signedChecks G pf ps U x rank ∅ ∅ hΔ ht n) (arity s) B i).φ a c) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Lift.gates, Fin.cons_zero]
    refine clears_dvd (terminal_clear a.2.1) ?_
    rw [factorDen, ← mul_assoc]
    exact dvd_mul_left _ _
  · rw [Lift.gates, Fin.cons_succ]
    refine clears_dvd
      (signedChecks_clears G pf ps U x hΔ ht rank ∅ ∅ hE n j a.1 c.1) ?_
    rw [factorDen, factorDen, ← mul_assoc]
    exact dvd_mul_right _ _

theorem atom_k (hb : ∀ a ∈ Device.tops s, ∀ v, Clears D (b a v))
    (n : ℕ) (i : Fin (n+1)) (p : Option C) (a : C) :
    Clears (kernelDen Δ * common D (arity s) (table b s))
      ((Physical.atom G pf ps U x rank hΔ hinj s B b S hv n).tree.κ i p a) :=
  chain_clear G pf ps U x hΔ hinj s b S hv hb n i
    (p.map (Physical.code V E Δ (arity s) B).symm) ((Physical.code V E Δ (arity s) B).symm a)

theorem atom_f (n : ℕ) (i : Fin ((n+1)*(n+1)+1+1)) (a c : C) :
    Clears (factorDen Δ (2^B))
      (((Physical.atom G pf ps U x rank hΔ hinj s B b S hv n).fs i).φ a c) :=
  gate_clear G pf ps U x rank hΔ s n i
    ((Physical.code V E Δ (arity s) B).symm a)
    ((Physical.code V E Δ (arity s) B).symm c)

theorem atom_input (hb : ∀ a ∈ Device.tops s, ∀ v, Clears D (b a v))
    (n : ℕ) :
    Nonempty (Compact.DP.Input
      (Physical.atom G pf ps U x rank hΔ hinj s B b S hv n).tree
      (Physical.atom G pf ps U x rank hΔ hinj s B b S hv n).fs
      (kernelDen Δ * common D (arity s) (table b s)) (factorDen Δ (2^B))) :=
  Compact.DP.input_nonempty _ _ (atom_k G pf ps U x rank hΔ hinj s b S hv hb n)
    (atom_f G pf ps U x rank hΔ hinj s b S hv n)

end Graph

end CriticalCounting.Ising.Spine.PhysicalDen
