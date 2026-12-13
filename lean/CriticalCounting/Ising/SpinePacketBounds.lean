import CriticalCounting.Ising.SpinePacketQ

/-!
# Size and common denominator of a retained packet

One child stores stamped rows from one actual unmasked candidate. The
row count is linear in the number of occurrences, including the root,
and in the number of ports. An expansion cycle uses an external edge at
most once, so one copy of the common edge denominator suffices per cycle.

Integration notes (review). Scope (review 2026-12-13). This module gives two per-packet bounds for rational packets that are Stored (SpinePacketQ) for an actual device candidate on the canonical port model: X = G.expand Δ pf ps, A = Polymer.ordered G pf ps rank, w = wEnv. stored_clear: if q is an exact rational edge vector ((q e : ℝ) = G.t e), T ∈ candidates X A U v s and Stored X A wEnv v T d, then Clears ((TapeInt.den q)^(s.nodes+1)) (d.sign). TapeInt.den q is the product of all edge denominators, not an lcm, as in the paper's 'products of all input-entry denominators'. One copy is paid per cycle (the root plus s.nodes forest cycles). Equality edges cost nothing, and an external edge contributes (Δ−1)·q_e. The scale is positive by TapeInt.den_pos, so the statement is not the vacuous D = 0 case. stored_card: with injective port map and injective rank, d.rows.card ≤ (s.nodes+1)·|V×Fin Δ|. This is a product of the occurrence count and the port count, through the generic rows_card and slot_card (Nodup chosen traversal). Neither result assumes Safe or a nonzero signed value. What is not proved: no magnitude bound on the sign or the cleared numerator (abs_ratioW_le is not invoked), no bound on stamp values (cf. AncestorMask.rows_bounds), and no bit-length statement beyond combining with TapeInt.den_le. The D-hypothesis of SpinePacketQ.factorQ_clear / SpinePacketWitness.guards_clear is only partly served. The clearing scale here depends on the shape, while those lemmas need one D for all slots. Non-Stored and garbage buffer entries are not covered, and main/root signs (RationalPort.signQ) are not treated. The module does not touch the n-uniform base-chain clearing (SpineMicroQ's ha; SpineScales.chainQ_clear/startScale, still not installed). clear_mul, clear_prod, clear_weight and rows_card are generic lemmas that would belong in Denominators / AncestorMask. single_clear and one_cycle's external-edge arithmetic parallel RationalPort.edge_scale and signQ_cast. 'Size' and 'linear' mean row cardinality, not bits or cost; this project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-packet-bounds (#print lines removed); rechecked here.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-packet-bounds (sha256 c5ab96c9...; #print/#check lines removed); rechecked here.
-/
open Finset
open CriticalCounting.Integration
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.PacketQ

open WeightedMultigraph AncestorMask Station Retain PortEvents Proposal Device WalkNorm
open Denominators
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

theorem clear_mul {d e : ℕ} {x y : ℝ} (hx : Clears d x) (hy : Clears e y) :
    Clears (d*e) (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a*b,?_⟩
  rw [Int.cast_mul, Nat.cast_mul, ← ha, ← hb]
  ring

theorem clear_prod (d : E → ℕ) (r : E → ℝ) (h : ∀ e, Clears (d e) (r e)) (C : Finset E) :
    Clears (∏ e, d e) (∏ e ∈ C, r e) := by
  apply clears_dvd _ (prod_dvd_prod_of_subset C univ d (subset_univ _))
  induction C using Finset.induction_on with
  | empty => simpa using clears_one 1
  | @insert e C he ih =>
    rw [prod_insert he, prod_insert he]
    exact clear_mul (h e) ih

theorem clear_weight {D : ℕ} {r : E → ℝ} (h : ∀ C : Finset E, Clears D (∏ e ∈ C, r e))
    (F : CycleForest E) : Clears (D ^ F.size) (F.weight r) := by
  induction F with
  | nil => simp only [CycleForest.weight, CycleForest.size, pow_zero]; exact clears_one _
  | skip F ih => exact ih
  | cons C K F ihK ihF =>
    rw [CycleForest.weight, CycleForest.size, show K.size + F.size + 1 =
      1 + K.size + F.size by omega, pow_add, pow_add, pow_one]
    exact clear_mul (clear_mul (h C) ihK) ihF

theorem rows_card {H : WeightedMultigraph V E} {ord : V → Finset E → List V}
    {W : Finset V} (B : ℕ)
    (hl : ∀ v, ∀ C ∈ H.polymersThrough v W, (ord v C).length + 1 ≤ B)
    (p a : ℕ) (vs : List V) (F : CycleForest E) (hu : Unmasked ord H W vs F) :
    (rows ord p a vs F).card ≤ vs.length + F.size * B := by
  induction F generalizing p a vs with
  | nil => cases vs <;> simp [rows, CycleForest.size]
  | skip F ih =>
    cases vs with
    | nil => simp [rows]
    | cons v vs =>
      rw [Unmasked] at hu
      rw [rows, CycleForest.size, List.length_cons]
      exact (card_insert_le _ _).trans (by have := ih p a vs hu; omega)
  | cons C K F ihK ihF =>
    cases vs with
    | nil => simp [rows]
    | cons v vs =>
      rw [Unmasked] at hu
      rw [rows, CycleForest.size, Nat.add_mul, Nat.add_mul, one_mul]
      refine (card_union_le _ _).trans
        ((Nat.add_le_add (card_insert_le _ _) le_rfl).trans ?_)
      have hc := hl v C hu.1
      have hk := ihK a (a+1) (ord v C) hu.2.1
      have hf := ihF p (a+1+K.size) (v::vs) hu.2.2
      omega

theorem single_clear (r : ℚ) : Clears r.den (r : ℝ) := by
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have h : r * r.den = (r.num : ℚ) := by
    simpa only [Rat.num_div_den] using div_mul_cancel₀ (r.num : ℚ) hd
  exact ⟨r.num, by exact_mod_cast h⟩

section Graph
variable {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (rank : XDart V E Δ → ℕ) (hinj : Function.Injective (G.endPort pf ps))
  (q : E → ℚ) (hq : ∀ e, (q e : ℝ) = G.t e)

local notation "X" => G.expand Δ pf ps
local notation "A" => Polymer.ordered G pf ps rank
local notation "P" => V × Fin Δ
local notation "NP" => Fintype.card (P)
local notation "Edge" => XEdge V E Δ
local notation "Tot" => TapeInt.den q

include hq in
/-- Each subset of expanded edges incurs at most one denominator per
external edge, while the equality edges cost exactly one. -/
theorem one_cycle (C : Finset (Edge)) :
    Clears (Tot) (∏ e ∈ C, (X).t e / wEnv e) := by
  let d : Edge → ℕ := Sum.elim (fun _ => 1) (fun e => (q e).den)
  have hd : ∏ e, d e = Tot := by
    rw [Fintype.prod_sum_type]
    simp [d, TapeInt.den]
  rw [← hd]
  apply clear_prod
  rintro (a|e)
  · change Clears 1 ((1 : ℝ) / 1)
    rw [div_one]
    exact clears_one 1
  · change Clears (q e).den (G.t e / (1 / dR Δ))
    rw [← hq e, one_div, div_inv_eq_mul, mul_comm]
    exact clears_nat_mul (single_clear (q e)) (Δ-1)

include hq in
theorem stored_clear {v : P} {s : PlaneShape} {T : Retain.Tree (Edge)}
    {U : Finset (P)} {d : Data (P)}
    (hc : T ∈ candidates X A U v s) (h : Stored X A wEnv v T d) :
    Clears ((Tot) ^ (s.nodes + 1)) (d.sign : ℝ) := by
  have hsize := ((mem_candidates X A).mp hc).1.2.2
  rw [h.2, Device.ratioW, ← hsize, pow_succ']
  exact clear_mul (one_cycle G pf ps q hq T.1)
    (clear_weight (one_cycle G pf ps q hq) T.2)

include hinj in
theorem slot_card (hr : Function.Injective rank) (U : Finset (P))
    (v : P) (C : Finset (Edge)) (hc : C ∈ (X).polymersThrough v U) :
    (A v C).length + 1 ≤ NP := by
  have h := (Polymer.chosen_spec G pf ps rank (G.degree_expand_le pf ps hinj)
    (expand_isLoopless_of_inj G pf ps hinj) hr hc).1
  have t := Polymer.slot_spec G pf ps h
  have hn : (v :: A v C).Nodup := List.nodup_cons.mpr ⟨t.2.1,t.1⟩
  have hle := card_le_univ (v :: A v C).toFinset
  rw [List.toFinset_card_of_nodup hn,List.length_cons] at hle
  exact hle

include hinj in
theorem stored_card (hr : Function.Injective rank) {v : P} {s : PlaneShape}
    {T : Retain.Tree (Edge)} {U : Finset (P)} {d : Data (P)}
    (hc : T ∈ candidates X A U v s) (h : Stored X A wEnv v T d) :
    d.rows.card ≤ (s.nodes + 1) * NP := by
  obtain ⟨hC,hu,hs⟩ := ((mem_candidates X A).mp hc).1
  have hslot := slot_card G pf ps rank hinj hr U
  have hvs := hslot v T.1 hC
  have hrows := rows_card NP hslot 0 1 (A v T.1) T.2 hu
  rw [hs] at hrows
  rw [h.1, treeRows, Nat.add_mul, one_mul]
  exact (card_insert_le _ _).trans (by omega)

end Graph
end CriticalCounting.Ising.Spine.PacketQ
