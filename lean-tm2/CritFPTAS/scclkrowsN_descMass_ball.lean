import CritFPTAS.SCClkRowsDefsStmt

/-!
# scclkrows node `descMass_ball` ([DESC-MASS]) — PROVED

Frozen statement: `SCClkRowsNodes.lean:312` (`CritFPTAS.SCClkRows.N.descMass_ball`, template sha256
`9cf16fa6…612466`); signature copied from `frozen/scclkrows/plan/PlanSigs.lean`; design report
`formalization/reports/SCCLKROWS-design.md` §11. `may_assume`: none. Node-file convention (§11.2):
namespace `CritFPTAS.SCClkRows.NP`; `NP.descMass_ball_proof` (the name of the prover task) and
`NP.descMass_ball` (plan name) both have the frozen type verbatim; `NP.descMass_ball_asStmt :
DescMassStmt d`; helpers prefixed `descMass_ball_`.

Source (exterior.tex Lemma `covsum`, proof): "Give a descent node at depth `l` its nominal mass
`d^{-l}` times the product of angular weights to that node, with no inflation. We claim that the
total mass of visits to `𝓑_b` is at most `C_b` for every fixed `b`. The first node costs a
constant. Thereafter the mass cannot increase by (raised). At any node with a nonreversing route of
length at most `b` in `H` to a root, starting without reversing the incoming edge, at least a fixed
fraction of its mass is lost within the next `b+1` generations. … For a visit whose shortest route
starts by reversing, follow that route back along the descent while the two agree."

## Proof

Write `w(q,c) = d⁻¹·d√(p_q p_c) = √(p_q p_c)` for the uninflated edge factor of a descent edge, so a
node of depth `l` has mass `∏ w = d^{-l} ∏ d√(p p')` (`angMass`). Everything is a recursion on the
descent tree (`SCGen.opathsN`, fuel `|T|+1`); no tree bijection is needed.

1. **Row facts** (`descMass_ball_row`). At a noninitial node `q` (parent vertex `y` deleted and
   adjacent, `descMass_ball_NI`) there are `≤ d` children (`descMass_ball_len_le`); padding the
   child occupancies by zeros (`descMass_ball_sum_fin_pad`, `SCGen.prod_fin_pad`) gives a vector
   `p : Fin d → ℝ` in `[0, λ_c/(1+λ_c)]` with `p_q = parentOcc (b_v) p` (`descMass_ball_parentOcc`,
   from `SCGen.vacf_kids_prod`, `Zf_delete`, `occf_self`). With `m₂ = E_i w_i² = rowMean 2` and
   `M₁ = Σ_c w(q,c)`: `M₁² ≤ m₂` (Cauchy–Schwarz), `m₂ ≤ 1` (`SCAng.c5_global_b`, `b = 2`,
   `t = 0`), and `c₀ ≤ 1 − m₂ + d⁻¹ w_i²` (`SCAng.c5t_removed_slot`, `b = 2`, `t = 0`). Hence
   `M₁ ≤ 1`; a missing slot gives `M₁ ≤ 1 − c₀/2`; at a present slot `c`, either `M₁ ≤ 1 − c₀/4`
   or `p_q p_c ≥ c₀/(2d)` (the "otherwise the prescribed next edge carries a fixed fraction").
2. **Good nodes lose** (`descMass_ball_good`, induction on the route): if `v_q` has a path of `H`
   of length `k` to a root avoiding the parent vertex, then `1 − R_r(q) ≥ (c₀/4)·e^k` for all
   `r ≥ k+1`, where `R_r(q)` is the normalized mass at relative depth `r` and
   `e = min(1, √(c₀/(2d)))`. At a root the row misses the slot of its pivot neighbour (outside `T`)
   and that of the parent; if the next route vertex is absent the row misses that slot too;
   otherwise either the row loses `c₀/4` or the route child carries `e` and the induction applies
   (`descMass_ball_loss`: `1 − R_{r+1}(q) = (1 − M₁) + Σ_c w(1 − R_r(c))`).
3. **Bad nodes** (`descMass_ball_bad_back`, `descMass_ball_bad_jb`): a node in `𝓑_a` without such a
   route of length `≤ a` has every short route through its parent, so its parent lies in `𝓑_a` and
   `1 + jb(child) ≤ jb(parent)` with `jb(y) = #{k < a : dist_H(y,X) ≤ k} ≤ a`. This replaces the
   source's "follow that route back along the descent" by a prepaid potential.
4. **Potential** (`descMass_ball_claim`, induction on the fuel): at a noninitial node,
   `tot(q) ≤ A·Σ_{r≤a} R_r(q) + bt(q)` with `A = (a+1)/((c₀/4)e^a)` and `bt = 1 + jb` on bad nodes,
   `0` otherwise; the telescoping identity `Σ_c w·S(c) = S(q) − 1 + R_{a+1}(q)` does the
   "summing the losses over starting generations counts each loss at most `b+1` times".
5. **Initial node** (`descMass_ball_core`): at most `d+1` children, each factor `≤ 1`:
   `Σ_{z∈𝓑_a} angMass ≤ 1 + (d+1)(A(a+1) + 1 + a)`, a constant of `d` and `a` only.

`descMass_ball_core` is the generic form (any graph of maximum degree `≤ d+1`, a subgraph `H`
whose roots have a neighbour outside `T`); the frozen statement is its instance at `G = G[S]`
(`DirectedProblem.GS_degree_le`), `H = exH`, `X = exX`, `B = ballX` (roots are adjacent to a pivot,
which is not in `T ⊆ S ∖ V(P_t)`). The bare-liveness hypothesis is not needed.

Reuse: `SCAng.c5_global_b`, `SCAng.c5t_removed_slot`, `SCAng.rowMean`, `SCAng.infW`, `SCAng.angW`,
`parentOcc`, `lamc_pos` (root); `SCGen.kids`, `opathsN`, `occf`, `vacf`, `Zf`, `IsSlotOrder`,
`mem_kids`, `kids_root_mem`, `length_kids`, `sdiff_ord_eq_delN`, `vacf_kids_prod`, `Zf_delete`,
`occf_self`, `occf_of_notMem`, `one_le_Zf`, `vacf_bounds`, `prod_fin_pad`, `sum_map_flatMap`
(`SCGenOrdPath`, frozen `sngen`); `DirectedProblem.GS_degree_le` (ScaleLocal); SC-FOREST `exH`,
`exX`, `extG`, `extRoots`; Mathlib `sq_sum_le_card_mul_sum_sq`, `Walk.bypass`, `bypass_isPath`,
`length_bypass_le_length`, `take_spec`, `takeUntil`, `dropUntil`, `cons_isPath_iff`,
`List.sum_le_sum`, `List.single_le_sum`, `List.sum_le_card_nsmul`, `List.sum_map_mul_left`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

/-! ### Part 1: padding, occupancies and the row inequality at a descent node -/

/-- Padding a short list by zeros (sum version of `SCGen.prod_fin_pad`). -/
theorem descMass_ball_sum_fin_pad {α : Type*} (g : α → ℝ) (L : List α) {k : ℕ}
    (hk : L.length ≤ k) :
    ∑ i : Fin k, ((L[(i : ℕ)]?).map g).getD 0 = (L.map g).sum := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ,
      List.map_cons, List.sum_cons]
    rw [ih (by simp at hk; omega)]
    rfl

section occ

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem descMass_ball_occ_vac {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {v : V}
    (hv : v ∈ T) : SCGen.occf G b T v = 1 - SCGen.vacf G b T v := by
  have hT : SCGen.Zf G b T ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb T)).ne'
  rw [SCGen.occf_self (G := G) b hv, SCGen.vacf]
  have h := SCGen.Zf_delete (G := G) b hv
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hT]
  linarith

theorem descMass_ball_occ_bounds {lam : ℝ} {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (hbl : ∀ v, b v ≤ lam) (T : Finset V) (v : V) :
    0 ≤ SCGen.occf G b T v ∧ SCGen.occf G b T v ≤ lam / (1 + lam) := by
  have hlam : 0 ≤ lam := (hb v).trans (hbl v)
  have hl1 : 0 ≤ lam / (1 + lam) := by positivity
  by_cases hv : v ∈ T
  · rw [descMass_ball_occ_vac G hb hv]
    have hvb := SCGen.vacf_bounds (G := G) hb hbl T v
    have e : lam / (1 + lam) = 1 - 1 / (1 + lam) := by field_simp; ring
    constructor
    · linarith [hvb.2]
    · rw [e]; linarith [hvb.1]
  · rw [SCGen.occf_of_notMem b hv]
    exact ⟨le_rfl, hl1⟩

/-- The occupancy of a node is the parent occupancy of its padded child occupancies
(ordered recursion `SCGen.vacf_kids_prod`, `SCGen.Zf_delete`, `SCGen.occf_self`). -/
theorem descMass_ball_parentOcc {d : ℕ} {lam : ℝ} {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (hbl : ∀ v, b v ≤ lam) {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {q : Finset V × V} (hq : q.2 ∈ q.1)
    (hlen : (SCGen.kids (q.1.erase q.2) (ord q.1 q.2)).length ≤ d) :
    SCGen.occf G b q.1 q.2 = parentOcc (b q.2) (fun i : Fin d =>
      (((SCGen.kids (q.1.erase q.2) (ord q.1 q.2))[(i : ℕ)]?).map
        (fun c => SCGen.occf G b c.1 c.2)).getD 0) := by
  set L := SCGen.kids (q.1.erase q.2) (ord q.1 q.2) with hL
  have hlam : 0 ≤ lam := (hb q.2).trans (hbl q.2)
  have hZpos : ∀ R : Finset V, 0 < SCGen.Zf G b R := fun R =>
    lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb R)
  have hZ : ∀ R ⊆ q.1, SCGen.Zf G b R ≠ 0 := fun R _ => (hZpos R).ne'
  have hprod := SCGen.vacf_kids_prod (G := G) b (ord q.1 q.2)
    (SCGen.sdiff_ord_eq_delN hord q.1 q.2) hZ
  have hdel := SCGen.Zf_delete (G := G) b hq
  have hocc := SCGen.occf_self (G := G) b hq
  have hmemL : ∀ c ∈ L, c.2 ∈ c.1 := fun c hc =>
    SCGen.kids_root_mem (fun x hx => by
      have h := ((hord q.1 q.2).2 x).1 hx
      exact mem_erase.2 ⟨h.2.1, h.1⟩) (hord q.1 q.2).1 hc
  have hpad : ∏ i : Fin d, (1 - (((L[(i : ℕ)]?).map (fun c => SCGen.occf G b c.1 c.2)).getD 0)) =
      (L.map (fun c => SCGen.vacf G b c.1 c.2)).prod := by
    rw [← SCGen.prod_fin_pad (fun c : Finset V × V => SCGen.vacf G b c.1 c.2) L hlen]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases h : L[(i : ℕ)]? with
    | none => simp
    | some c =>
      simp only [Option.map_some, Option.getD_some]
      rw [descMass_ball_occ_vac G hb (hmemL c (List.mem_of_getElem? h))]
      ring
  set PP := (L.map (fun c => SCGen.vacf G b c.1 c.2)).prod with hPP
  have hPPpos : 0 < PP := by
    apply List.prod_pos
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    have := (SCGen.vacf_bounds (G := G) hb hbl c.1 c.2).1
    exact lt_of_lt_of_le (by positivity) this
  unfold parentOcc
  rw [Finset.prod_inv_distrib, hpad, hocc, hdel, hprod]
  have hZe := hZpos (q.1.erase q.2)
  have hbv := hb q.2
  have h1 : 0 < PP⁻¹ + b q.2 := by have := inv_pos.2 hPPpos; linarith
  have h2 : 0 < SCGen.Zf G b (q.1.erase q.2) +
      b q.2 * (SCGen.Zf G b (q.1.erase q.2) * PP) := by positivity
  rw [div_eq_div_iff h2.ne' h1.ne']
  field_simp

end occ

/-! ### The row inequality for a padded row (SCAng `c5_global_b`, `c5t_removed_slot` at `b = 2`,
`t = 0`) -/

section rowvec

theorem descMass_ball_infW_zero (d : ℕ) (lam : ℝ) (p : Fin d → ℝ) (i : Fin d) :
    SCAng.infW d lam 0 p i = (d : ℝ) * Real.sqrt (parentOcc lam p * p i) := by
  unfold SCAng.infW SCAng.angW
  simp

theorem descMass_ball_infW_sq (d : ℕ) (lam : ℝ) (p : Fin d → ℝ) (i : Fin d)
    (h : 0 ≤ parentOcc lam p * p i) :
    SCAng.infW d lam 0 p i ^ (2 : ℝ) = (d : ℝ) ^ 2 * (parentOcc lam p * p i) := by
  rw [descMass_ball_infW_zero, Real.rpow_two, mul_pow, Real.sq_sqrt h]

theorem descMass_ball_rowMean (d : ℕ) (hd : 1 ≤ d) (lam : ℝ) (p : Fin d → ℝ)
    (h : ∀ i, 0 ≤ parentOcc lam p * p i) :
    SCAng.rowMean 2 (SCAng.infW d lam 0 p) = (d : ℝ) * ∑ i, parentOcc lam p * p i := by
  unfold SCAng.rowMean
  have hd' : (d : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  simp_rw [descMass_ball_infW_sq d lam p _ (h _)]
  rw [← mul_sum]
  field_simp

/-- The row facts: first moment `M₁ = Σᵢ √(P pᵢ) ≤ 1`; a missing slot loses `c₀/2`; at a present
slot `i` either `M₁` loses `c₀/4` or the slot carries `P pᵢ ≥ c₀/(2d)`. -/
theorem descMass_ball_rowvec {d : ℕ} (hd : 1 ≤ d) {c₀ lam : ℝ} {p : Fin d → ℝ}
    (hP : ∀ i, 0 ≤ parentOcc lam p * p i)
    (hglob : SCAng.rowMean 2 (SCAng.infW d lam 0 p) ≤ 1)
    (hrem : ∀ i, c₀ ≤ 1 - SCAng.rowMean 2 (SCAng.infW d lam 0 p) +
      (d : ℝ)⁻¹ * SCAng.infW d lam 0 p i ^ (2 : ℝ)) :
    (∑ i, Real.sqrt (parentOcc lam p * p i)) ≤ 1 ∧
    (∀ i, p i = 0 → (∑ i, Real.sqrt (parentOcc lam p * p i)) ≤ 1 - c₀ / 2) ∧
    (∀ i, (∑ i, Real.sqrt (parentOcc lam p * p i)) ≤ 1 - c₀ / 4 ∨
      c₀ / (2 * d) ≤ parentOcc lam p * p i) := by
  have hdpos : (0 : ℝ) < d := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  set P := parentOcc lam p with hPdef
  set m2 := (d : ℝ) * ∑ i, P * p i with hm2
  have hrm : SCAng.rowMean 2 (SCAng.infW d lam 0 p) = m2 := descMass_ball_rowMean d hd lam p hP
  rw [hrm] at hglob hrem
  have hrem' : ∀ i, c₀ ≤ 1 - m2 + d * (P * p i) := by
    intro i
    have := hrem i
    rw [descMass_ball_infW_sq d lam p i (hP i)] at this
    have e : (d : ℝ)⁻¹ * ((d : ℝ) ^ 2 * (P * p i)) = d * (P * p i) := by
      field_simp
    linarith
  set M1 := ∑ i, Real.sqrt (P * p i) with hM1
  have hM10 : 0 ≤ M1 := sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hm20 : 0 ≤ m2 := mul_nonneg hdpos.le (sum_nonneg fun i _ => hP i)
  have hCS : M1 ^ 2 ≤ m2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d)))
      (f := fun i => Real.sqrt (P * p i))
    simp only [card_univ, Fintype.card_fin] at h
    simp_rw [Real.sq_sqrt (hP _)] at h
    exact h
  have hc₀1 : c₀ ≤ 1 := by
    -- from a missing or present slot: c₀ ≤ 1 - m2 + d P p_i and m2 ≥ d P p_i
    obtain ⟨i⟩ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have h1 := hrem' i
    have h2 : (d : ℝ) * (P * p i) ≤ m2 := by
      rw [hm2]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun j => P * p j) (fun j _ => hP j) (mem_univ i)) hdpos.le
    linarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · intro i hi
    have h := hrem' i
    rw [hi, mul_zero, mul_zero, add_zero] at h
    nlinarith
  · intro i
    by_cases hm : m2 ≤ 1 - c₀ / 2
    · left; nlinarith
    · right
      push Not at hm
      have h := hrem' i
      rw [div_le_iff₀ (by positivity)]
      nlinarith

end rowvec

/-! ### Part 2: descent nodes, normalized masses, the visit sum -/

section node

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The children of a descent node `q = (T_q, v_q)` (ordered deletion, `SCGen.kids`). -/
def descMass_ball_kids (ord : Finset V → V → List V) (q : Finset V × V) :
    List (Finset V × V) :=
  SCGen.kids (q.1.erase q.2) (ord q.1 q.2)

/-- The uninflated edge factor `d⁻¹ · d√(p_q p_c) = √(p_q p_c)` from `q` to its child `c`. -/
def descMass_ball_w (b : V → ℝ) (q c : Finset V × V) : ℝ :=
  Real.sqrt (SCGen.occf G b q.1 q.2 * SCGen.occf G b c.1 c.2)

/-- The first moment `M₁(q) = Σ_c √(p_q p_c)` of the row at `q`. -/
def descMass_ball_M1 (b : V → ℝ) (ord : Finset V → V → List V) (q : Finset V × V) : ℝ :=
  ((descMass_ball_kids ord q).map (fun c => descMass_ball_w G b q c)).sum

/-- The normalized mass of the descendants of `q` at relative depth `r`. -/
def descMass_ball_R (b : V → ℝ) (ord : Finset V → V → List V) : ℕ → Finset V × V → ℝ
  | 0, _ => 1
  | r + 1, q => ((descMass_ball_kids ord q).map (fun c =>
      descMass_ball_w G b q c * descMass_ball_R b ord r c)).sum

/-- A **noninitial** node inside `T` with parent vertex `y` (deleted, adjacent). -/
def descMass_ball_NI (T : Finset V) (q : Finset V × V) (y : V) : Prop :=
  q.2 ∈ q.1 ∧ q.1 ⊆ T ∧ y ∈ T ∧ y ∉ q.1 ∧ G.Adj y q.2

/-- The visit sum to `B` of the descent from `q`, with fuel `n` (normalized so that `q` has mass
one): `Σ_{z∈B} Σ_{Γ : q → z} d^{-|Γ|} ∏ d√(p p')`. -/
def descMass_ball_tot (d : ℕ) (b : V → ℝ) (ord : Finset V → V → List V) (B : Finset V)
    (n : ℕ) (q : Finset V × V) : ℝ :=
  ∑ z ∈ B, ((SCGen.opathsN ord n q.1 q.2 z).map (fun Γ =>
    ((d : ℝ)⁻¹) ^ Γ.length * angProd G d b (SCGen.occf G b q.1 q.2) Γ)).sum

variable {G}

theorem descMass_ball_child {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {T : Finset V} {q c : Finset V × V} (h1 : q.2 ∈ q.1) (h2 : q.1 ⊆ T)
    (hc : c ∈ descMass_ball_kids ord q) : descMass_ball_NI G T c q.2 := by
  obtain ⟨hsub, hmem⟩ := SCGen.mem_kids hc
  have hord' := ((hord q.1 q.2).2 c.2).1 hmem
  refine ⟨?_, hsub.trans ((erase_subset _ _).trans h2), h2 h1,
    fun h => (mem_erase.1 (hsub h)).1 rfl, hord'.2.2⟩
  exact SCGen.kids_root_mem (fun x hx => by
      have h := ((hord q.1 q.2).2 x).1 hx
      exact mem_erase.2 ⟨h.2.1, h.1⟩) (hord q.1 q.2).1 hc

theorem descMass_ball_NI_child {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {T : Finset V} {q c : Finset V × V} {y : V} (hq : descMass_ball_NI G T q y)
    (hc : c ∈ descMass_ball_kids ord q) : descMass_ball_NI G T c q.2 :=
  descMass_ball_child hord hq.1 hq.2.1 hc

theorem descMass_ball_len_root {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) (q : Finset V × V) :
    (descMass_ball_kids ord q).length ≤ d + 1 := by
  unfold descMass_ball_kids
  rw [SCGen.length_kids, ← List.toFinset_card_of_nodup (hord q.1 q.2).1]
  have hs : (ord q.1 q.2).toFinset ⊆ G.neighborFinset q.2 := by
    intro x hx
    rw [List.mem_toFinset, (hord q.1 q.2).2 x] at hx
    exact (G.mem_neighborFinset _ _).2 hx.2.2
  have hc := card_le_card hs
  rw [G.card_neighborFinset_eq_degree] at hc
  exact hc.trans (hdeg q.2)

theorem descMass_ball_len_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {T : Finset V}
    {q : Finset V × V} {y : V} (hq : descMass_ball_NI G T q y) :
    (descMass_ball_kids ord q).length ≤ d := by
  obtain ⟨-, -, -, h4, h5⟩ := hq
  unfold descMass_ball_kids
  rw [SCGen.length_kids, ← List.toFinset_card_of_nodup (hord q.1 q.2).1]
  have hs : (ord q.1 q.2).toFinset ⊆ (G.neighborFinset q.2).erase y := by
    intro x hx
    rw [List.mem_toFinset, (hord q.1 q.2).2 x] at hx
    exact mem_erase.2 ⟨fun h => h4 (h ▸ hx.1), (G.mem_neighborFinset _ _).2 hx.2.2⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 h5.symm),
    G.card_neighborFinset_eq_degree] at hc
  have := hdeg q.2
  omega

/-- A second excluded neighbour `u` (absent from the node set) forces a missing slot. -/
theorem descMass_ball_len_lt {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {T : Finset V}
    {q : Finset V × V} {y u : V} (hq : descMass_ball_NI G T q y) (huy : u ≠ y)
    (hu : G.Adj q.2 u) (hu1 : u ∉ q.1) :
    (descMass_ball_kids ord q).length < d := by
  obtain ⟨-, -, -, h4, h5⟩ := hq
  unfold descMass_ball_kids
  rw [SCGen.length_kids, ← List.toFinset_card_of_nodup (hord q.1 q.2).1]
  have hs : (ord q.1 q.2).toFinset ⊆ ((G.neighborFinset q.2).erase y).erase u := by
    intro x hx
    rw [List.mem_toFinset, (hord q.1 q.2).2 x] at hx
    exact mem_erase.2 ⟨fun h => hu1 (h ▸ hx.1),
      mem_erase.2 ⟨fun h => h4 (h ▸ hx.1), (G.mem_neighborFinset _ _).2 hx.2.2⟩⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem (mem_erase.2 ⟨huy, (G.mem_neighborFinset _ _).2 hu⟩),
    card_erase_of_mem ((G.mem_neighborFinset _ _).2 h5.symm),
    G.card_neighborFinset_eq_degree] at hc
  have := hdeg q.2
  have h2 : 2 ≤ G.degree q.2 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hs2 : ({y, u} : Finset V) ⊆ G.neighborFinset q.2 := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (G.mem_neighborFinset _ _).2 h5.symm
      · exact (G.mem_neighborFinset _ _).2 hu
    have := card_le_card hs2
    rwa [card_pair huy.symm] at this
  omega

/-- **Row facts at a noninitial node** (from `SCAng.c5_global_b` and `SCAng.c5t_removed_slot` at
exponent `2`, no discount). -/
theorem descMass_ball_row {d : ℕ} (hd : 2 ≤ d) {c₀ : ℝ}
    (hglob : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) →
      (∀ i, p i ≤ lamc d / (1 + lamc d)) → SCAng.rowMean 2 (SCAng.infW d lam 0 p) ≤ 1)
    (hrem : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) →
      (∀ i, p i ≤ lamc d / (1 + lamc d)) → ∀ i, c₀ ≤ 1 - SCAng.rowMean 2 (SCAng.infW d lam 0 p) +
        (d : ℝ)⁻¹ * SCAng.infW d lam 0 p i ^ (2 : ℝ))
    (hdeg : ∀ v, G.degree v ≤ d + 1) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {T : Finset V}
    {q : Finset V × V} {y : V} (hq : descMass_ball_NI G T q y) :
    descMass_ball_M1 G b ord q ≤ 1 ∧
    ((descMass_ball_kids ord q).length < d → descMass_ball_M1 G b ord q ≤ 1 - c₀ / 2) ∧
    (∀ c ∈ descMass_ball_kids ord q, descMass_ball_M1 G b ord q ≤ 1 - c₀ / 4 ∨
      c₀ / (2 * d) ≤ SCGen.occf G b q.1 q.2 * SCGen.occf G b c.1 c.2) := by
  have hd1 : 1 ≤ d := by omega
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  have hbl : ∀ v, b v ≤ lamc d := fun v => (hb v).2
  have hlen := descMass_ball_len_le hdeg hord hq
  set L := descMass_ball_kids ord q with hL
  set pv : Fin d → ℝ := fun i => ((L[(i : ℕ)]?).map (fun c => SCGen.occf G b c.1 c.2)).getD 0
    with hpv
  have hP : SCGen.occf G b q.1 q.2 = parentOcc (b q.2) pv :=
    descMass_ball_parentOcc G hb0 hbl hord hq.1 hlen
  have hpv0 : ∀ i, 0 ≤ pv i := by
    intro i
    simp only [hpv]
    cases h : L[(i : ℕ)]? with
    | none => simp
    | some c => simpa using (descMass_ball_occ_bounds G hb0 hbl c.1 c.2).1
  have hpv1 : ∀ i, pv i ≤ lamc d / (1 + lamc d) := by
    intro i
    simp only [hpv]
    cases h : L[(i : ℕ)]? with
    | none => have := lamc_pos hd; simp; positivity
    | some c => simpa using (descMass_ball_occ_bounds G hb0 hbl c.1 c.2).2
  have hM1 : descMass_ball_M1 G b ord q = ∑ i, Real.sqrt (parentOcc (b q.2) pv * pv i) := by
    unfold descMass_ball_M1
    rw [← hL, ← descMass_ball_sum_fin_pad _ L hlen]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hP]
    simp only [hpv]
    cases h : L[(i : ℕ)]? with
    | none => simp
    | some c => simp [descMass_ball_w]
  have hPn : ∀ i, 0 ≤ parentOcc (b q.2) pv * pv i := fun i =>
    mul_nonneg (hP ▸ (descMass_ball_occ_bounds G hb0 hbl _ _).1) (hpv0 i)
  obtain ⟨r1, r2, r3⟩ := descMass_ball_rowvec hd1 hPn
    (hglob _ (hb0 _) (hbl _) pv hpv0 hpv1) (hrem _ (hb0 _) (hbl _) pv hpv0 hpv1)
  rw [hM1]
  refine ⟨r1, fun hlt => r2 ⟨L.length, hlt⟩ ?_, fun c hc => ?_⟩
  · simp [hpv]
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hc
    have hnl : n < L.length := by
      by_contra hcon
      rw [List.getElem?_eq_none (by omega)] at hn
      simp at hn
    have := r3 ⟨n, lt_of_lt_of_le hnl hlen⟩
    have hpvn : pv ⟨n, lt_of_lt_of_le hnl hlen⟩ = SCGen.occf G b c.1 c.2 := by
      simp [hpv, hn]
    rw [hpvn] at this
    rw [← hP] at this ⊢
    exact this

variable (G)

theorem descMass_ball_R_nonneg (b : V → ℝ) (ord : Finset V → V → List V) :
    ∀ r q, 0 ≤ descMass_ball_R G b ord r q
  | 0, _ => zero_le_one
  | r + 1, q => List.sum_nonneg (by
      intro x hx
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (Real.sqrt_nonneg _) (descMass_ball_R_nonneg b ord r c))

variable {G}

theorem descMass_ball_R_le_one {b : V → ℝ} {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) {T : Finset V}
    (hrow1 : ∀ q y, descMass_ball_NI G T q y → descMass_ball_M1 G b ord q ≤ 1) :
    ∀ r q y, descMass_ball_NI G T q y → descMass_ball_R G b ord r q ≤ 1 := by
  intro r
  induction r with
  | zero => intro q y _; exact le_rfl
  | succ r ih =>
    intro q y hq
    calc descMass_ball_R G b ord (r + 1) q
        = ((descMass_ball_kids ord q).map (fun c =>
            descMass_ball_w G b q c * descMass_ball_R G b ord r c)).sum := rfl
      _ ≤ ((descMass_ball_kids ord q).map (fun c => descMass_ball_w G b q c)).sum :=
          List.sum_le_sum fun c hc => by
            have := ih c q.2 (descMass_ball_NI_child hord hq hc)
            have hw : 0 ≤ descMass_ball_w G b q c := Real.sqrt_nonneg _
            nlinarith
      _ ≤ 1 := hrow1 q y hq

theorem descMass_ball_loss (b : V → ℝ) (ord : Finset V → V → List V) (r : ℕ)
    (q : Finset V × V) :
    1 - descMass_ball_R G b ord (r + 1) q = (1 - descMass_ball_M1 G b ord q) +
      ((descMass_ball_kids ord q).map (fun c =>
        descMass_ball_w G b q c * (1 - descMass_ball_R G b ord r c))).sum := by
  show 1 - ((descMass_ball_kids ord q).map (fun c =>
      descMass_ball_w G b q c * descMass_ball_R G b ord r c)).sum = _
  unfold descMass_ball_M1
  generalize descMass_ball_kids ord q = L
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    linarith

/-- No descent path from a node whose set misses `z` reaches `z`. -/
theorem descMass_ball_opathsN_nil {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {z : V} : ∀ (n : ℕ) (T : Finset V) (u : V), z ∉ T → u ≠ z →
      SCGen.opathsN ord n T u z = [] := by
  intro n
  induction n with
  | zero => intro T u _ _; rfl
  | succ n ih =>
    intro T u hz hu
    rw [SCGen.opathsN, if_neg hu, List.flatMap_eq_nil_iff]
    intro p hp
    have hk := SCGen.mem_kids hp
    have h2 : p.2 ∈ T := (((hord T u).2 p.2).1 hk.2).1
    rw [ih p.1 p.2 (fun h => hz (mem_erase.1 (hk.1 h)).2) (fun h => hz (h ▸ h2))]
    rfl

theorem descMass_ball_sum_list_comm {α β : Type*} (B : Finset β) (L : List α)
    (g : α → β → ℝ) :
    ∑ z ∈ B, (L.map (fun c => g c z)).sum = (L.map (fun c => ∑ z ∈ B, g c z)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.map_cons, List.sum_cons, sum_add_distrib, ih]

/-- The recursion of the visit sum: the node itself, plus the children with factor `√(p p_c)`. -/
theorem descMass_ball_tot_succ {d : ℕ} (hd0 : (d : ℝ) ≠ 0) (b : V → ℝ)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) (B : Finset V) (n : ℕ)
    (q : Finset V × V) :
    descMass_ball_tot G d b ord B (n + 1) q = (if q.2 ∈ B then 1 else 0) +
      ((descMass_ball_kids ord q).map (fun c =>
        descMass_ball_w G b q c * descMass_ball_tot G d b ord B n c)).sum := by
  unfold descMass_ball_tot
  have key : ∀ z, ((SCGen.opathsN ord (n + 1) q.1 q.2 z).map (fun Γ =>
      ((d : ℝ)⁻¹) ^ Γ.length * angProd G d b (SCGen.occf G b q.1 q.2) Γ)).sum =
      (if q.2 = z then 1 else 0) + ((descMass_ball_kids ord q).map (fun c =>
        descMass_ball_w G b q c * ((SCGen.opathsN ord n c.1 c.2 z).map (fun Γ =>
          ((d : ℝ)⁻¹) ^ Γ.length * angProd G d b (SCGen.occf G b c.1 c.2) Γ)).sum)).sum := by
    intro z
    by_cases h : q.2 = z
    · subst h
      rw [SCGen.opathsN, if_pos rfl, if_pos rfl]
      have h0 : ∀ c ∈ descMass_ball_kids ord q, SCGen.opathsN ord n c.1 c.2 q.2 = [] := by
        intro c hc
        obtain ⟨hsub, hmem⟩ := SCGen.mem_kids hc
        exact descMass_ball_opathsN_nil hord n c.1 c.2
          (fun hh => (mem_erase.1 (hsub hh)).1 rfl)
          (((hord q.1 q.2).2 c.2).1 hmem).2.1
      have hz : ((descMass_ball_kids ord q).map (fun c =>
          descMass_ball_w G b q c * ((SCGen.opathsN ord n c.1 c.2 q.2).map (fun Γ =>
            ((d : ℝ)⁻¹) ^ Γ.length * angProd G d b (SCGen.occf G b c.1 c.2) Γ)).sum)).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        rw [h0 c hc]
        simp
      rw [hz]
      simp [angProd]
    · rw [SCGen.opathsN, if_neg h, if_neg h, zero_add, SCGen.sum_map_flatMap]
      unfold descMass_ball_kids
      congr 1
      refine List.map_congr_left fun c _ => ?_
      rw [List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun γ _ => ?_
      simp only [Function.comp_apply, List.length_cons, angProd, descMass_ball_w]
      rw [pow_succ]
      field_simp
  rw [sum_congr rfl (fun z _ => key z), sum_add_distrib, sum_ite_eq, descMass_ball_sum_list_comm]
  congr 1
  congr 1
  refine List.map_congr_left fun c _ => ?_
  rw [mul_sum]

end node

/-! ### Part 3: distances to the roots, nonreversing routes, the bad chains -/

section routes

variable {V : Type*} [DecidableEq V]

/-- `D_k(y)`: a walk of `H` of length `≤ k` from `y` to a root (`ballX` at radius `k`). -/
def descMass_ball_D (H : SimpleGraph V) (X : Finset V) (k : ℕ) (y : V) : Prop :=
  ∃ i ∈ X, ∃ p : H.Walk y i, p.length ≤ k

/-- A **nonreversing route**: a path of `H` of length `≤ k` from `y` to a root avoiding the parent
vertex `y'`. -/
def descMass_ball_NR (H : SimpleGraph V) (X : Finset V) (k : ℕ) (y y' : V) : Prop :=
  ∃ i ∈ X, ∃ p : H.Walk y i, p.IsPath ∧ p.length ≤ k ∧ y' ∉ p.support

open Classical in
/-- `jb(y) = #{k < a : D_k(y)}` (`= a − dist_H(y, X)` on `𝓑_a`). -/
def descMass_ball_jb (H : SimpleGraph V) (X : Finset V) (a : ℕ) (y : V) : ℝ :=
  ∑ k ∈ range a, if descMass_ball_D H X k y then 1 else 0

open Classical in
/-- The prepaid cost of a **bad** node (in `𝓑_a` without a nonreversing route of length `≤ a`). -/
def descMass_ball_bt (H : SimpleGraph V) (X : Finset V) (a : ℕ) (y y' : V) : ℝ :=
  if descMass_ball_D H X a y ∧ ¬ descMass_ball_NR H X a y y' then
    1 + descMass_ball_jb H X a y else 0

theorem descMass_ball_D_mono {H : SimpleGraph V} {X : Finset V} {k k' : ℕ} (hk : k ≤ k') {y : V}
    (h : descMass_ball_D H X k y) : descMass_ball_D H X k' y := by
  obtain ⟨i, hi, p, hp⟩ := h
  exact ⟨i, hi, p, hp.trans hk⟩

/-- Every short route from a bad node passes through its parent: `D_k(u) ⇒ D_{k−1}(y)`. -/
theorem descMass_ball_bad_back {H : SimpleGraph V} {X : Finset V} {a : ℕ} {u y : V}
    (huy : u ≠ y) (hNR : ¬ descMass_ball_NR H X a u y) {k : ℕ} (hk : k ≤ a)
    (hD : descMass_ball_D H X k u) : 1 ≤ k ∧ descMass_ball_D H X (k - 1) y := by
  obtain ⟨i, hi, p, hp⟩ := hD
  have hbl := p.length_bypass_le_length
  by_cases hy : y ∈ p.bypass.support
  · have hsplit := p.bypass.take_spec hy
    have hlen := congrArg Walk.length hsplit
    rw [Walk.length_append] at hlen
    have h1 : (p.bypass.takeUntil y hy).length ≠ 0 := fun h0 =>
      huy (Walk.eq_of_length_eq_zero h0)
    refine ⟨by omega, i, hi, p.bypass.dropUntil y hy, by omega⟩
  · exact absurd ⟨i, hi, p.bypass, p.bypass_isPath, hbl.trans (hp.trans hk), hy⟩ hNR

theorem descMass_ball_jb_nonneg (H : SimpleGraph V) (X : Finset V) (a : ℕ) (y : V) :
    0 ≤ descMass_ball_jb H X a y := by
  unfold descMass_ball_jb
  exact sum_nonneg fun k _ => by split_ifs <;> norm_num

theorem descMass_ball_jb_le (H : SimpleGraph V) (X : Finset V) (a : ℕ) (y : V) :
    descMass_ball_jb H X a y ≤ a := by
  classical
  unfold descMass_ball_jb
  calc (∑ k ∈ range a, if descMass_ball_D H X k y then (1 : ℝ) else 0)
      ≤ ∑ _k ∈ range a, (1 : ℝ) := sum_le_sum fun k _ => by split_ifs <;> norm_num
    _ = a := by simp

theorem descMass_ball_bt_nonneg (H : SimpleGraph V) (X : Finset V) (a : ℕ) (y y' : V) :
    0 ≤ descMass_ball_bt H X a y y' := by
  unfold descMass_ball_bt
  have := descMass_ball_jb_nonneg H X a y
  split_ifs <;> linarith

theorem descMass_ball_bt_le (H : SimpleGraph V) (X : Finset V) (a : ℕ) (y y' : V) :
    descMass_ball_bt H X a y y' ≤ 1 + a := by
  unfold descMass_ball_bt
  have h1 := descMass_ball_jb_le H X a y
  have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  split_ifs <;> linarith

/-- **The bad chain moves away from the roots**: a bad child `u` of `y` has `y ∈ 𝓑_a` and
`1 + jb(u) ≤ jb(y)` (exterior.tex Lemma `covsum`: "For a visit whose shortest route starts by
reversing, follow that route back along the descent"). -/
theorem descMass_ball_bad_jb {H : SimpleGraph V} {X : Finset V} {a : ℕ} {u y : V} (huy : u ≠ y)
    (hD : descMass_ball_D H X a u) (hNR : ¬ descMass_ball_NR H X a u y) :
    descMass_ball_D H X a y ∧ 1 + descMass_ball_jb H X a u ≤ descMass_ball_jb H X a y := by
  classical
  obtain ⟨ha, hDy⟩ := descMass_ball_bad_back huy hNR le_rfl hD
  refine ⟨descMass_ball_D_mono (Nat.sub_le a 1) hDy, ?_⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  unfold descMass_ball_jb
  rw [sum_range_succ', sum_range_succ]
  have h0 : ¬ descMass_ball_D H X 0 u := fun h =>
    absurd (descMass_ball_bad_back huy hNR (Nat.zero_le _) h).1 (by norm_num)
  rw [if_neg h0, add_zero, if_pos (by simpa using hDy)]
  have hle : ∑ k ∈ range a', (if descMass_ball_D H X (k + 1) u then (1 : ℝ) else 0) ≤
      ∑ k ∈ range a', (if descMass_ball_D H X k y then (1 : ℝ) else 0) := by
    refine sum_le_sum fun k hk => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by simpa using (descMass_ball_bad_back huy hNR
        (by simp at hk; omega) h1).2) h2
    · norm_num
    · exact le_rfl
  linarith

end routes

/-! ### Part 4: the loss along a nonreversing route (good nodes) and the main claim -/

section claim

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A slot of the list is the vertex of some child. -/
theorem descMass_ball_exists_kid {R : Finset V} {l : List V} {u : V} (hu : u ∈ l) :
    ∃ c ∈ SCGen.kids R l, c.2 = u := by
  induction l generalizing R with
  | nil => simp at hu
  | cons x l ih =>
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ⟨(R, u), by simp [SCGen.kids], rfl⟩
    · obtain ⟨c, hc, hcu⟩ := ih (R := R.erase x) hu
      exact ⟨c, by simp [SCGen.kids, hc], hcu⟩

/-- **Good nodes lose a fixed fraction** (exterior.tex Lemma `covsum`: "At any node with a
nonreversing route of length at most `b` in `H` to a root … at least a fixed fraction of its mass is
lost within the next `b+1` generations. In fact a row with a missing child or a child weight less
than `1/2` loses a fixed fraction by (raised) and the argument of (removedslot). Otherwise the
prescribed next edge carries at least `1/(2d)` of the mass. The root row itself has a missing
child. This reasoning works for every choice of orders, also if a vertex along the route has been
removed"). Induction on the route. -/
theorem descMass_ball_good {d : ℕ} (hd : 2 ≤ d) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {b : V → ℝ} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V}
    (hrow : ∀ q y, descMass_ball_NI G T q y →
      descMass_ball_M1 G b ord q ≤ 1 ∧
      ((descMass_ball_kids ord q).length < d → descMass_ball_M1 G b ord q ≤ 1 - c₀ / 2) ∧
      (∀ c ∈ descMass_ball_kids ord q, descMass_ball_M1 G b ord q ≤ 1 - c₀ / 4 ∨
        c₀ / (2 * d) ≤ SCGen.occf G b q.1 q.2 * SCGen.occf G b c.1 c.2))
    {H : SimpleGraph V} {X : Finset V} (hHG : ∀ y u, H.Adj y u → G.Adj y u)
    (hX : ∀ i ∈ X, ∃ w, w ∉ T ∧ G.Adj w i) :
    ∀ {v i : V} (p : H.Walk v i), p.IsPath → i ∈ X → ∀ (q : Finset V × V) (y : V), q.2 = v →
      descMass_ball_NI G T q y → y ∉ p.support → ∀ r, p.length + 1 ≤ r →
        c₀ / 4 * (min 1 (Real.sqrt (c₀ / (2 * d)))) ^ p.length ≤
          1 - descMass_ball_R G b ord r q := by
  have hdpos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  set e := min 1 (Real.sqrt (c₀ / (2 * d))) with he
  have he0 : 0 ≤ e := le_min zero_le_one (Real.sqrt_nonneg _)
  have he1 : e ≤ 1 := min_le_left _ _
  have hR1 := descMass_ball_R_le_one hord (fun q y hq => (hrow q y hq).1)
  -- the loss lower bound from the first row
  have hfirst : ∀ q y, descMass_ball_NI G T q y → ∀ r, 1 ≤ r →
      1 - descMass_ball_M1 G b ord q ≤ 1 - descMass_ball_R G b ord r q := by
    intro q y hq r hr
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [descMass_ball_loss]
    have : 0 ≤ ((descMass_ball_kids ord q).map (fun c =>
        descMass_ball_w G b q c * (1 - descMass_ball_R G b ord r' c))).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      have := hR1 r' c q.2 (descMass_ball_NI_child hord hq hc)
      exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    linarith
  -- a missing slot gives the bound `c₀/2`
  have hmiss : ∀ q y, descMass_ball_NI G T q y → ∀ u, u ≠ y → G.Adj q.2 u → u ∉ q.1 →
      ∀ r, 1 ≤ r → ∀ k : ℕ, c₀ / 4 * e ^ k ≤ 1 - descMass_ball_R G b ord r q := by
    intro q y hq u huy hu hu1 r hr k
    have hlt := descMass_ball_len_lt hdeg hord hq huy hu hu1
    have h2 := (hrow q y hq).2.1 hlt
    have h3 := hfirst q y hq r hr
    have h4 : e ^ k ≤ 1 := pow_le_one₀ he0 he1
    nlinarith
  intro v i p
  induction p with
  | nil =>
    rename_i i0
    intro _ hi q y hqv hq hy r hr
    obtain ⟨w, hwT, hwi⟩ := hX i0 hi
    refine hmiss q y hq w (fun h => hwT (h ▸ hq.2.2.1)) (hqv ▸ hwi.symm)
      (fun h => hwT (hq.2.1 h)) r (by simpa using hr) 0
  | cons h p' ih =>
    rename_i v0 u0 i0
    intro hpath hi q y hqv hq hy r hr
    rw [Walk.cons_isPath_iff] at hpath
    rw [Walk.support_cons, List.mem_cons, not_or] at hy
    have hGu : G.Adj q.2 u0 := hqv ▸ hHG _ _ h
    have huy : u0 ≠ y := fun hh => hy.2 (hh ▸ p'.start_mem_support)
    rw [Walk.length_cons] at hr ⊢
    by_cases hu : u0 ∈ q.1
    · have hslot : u0 ∈ ord q.1 q.2 :=
        ((hord q.1 q.2).2 u0).2 ⟨hu, (G.ne_of_adj hGu).symm, hGu⟩
      obtain ⟨c, hc, hcu⟩ := descMass_ball_exists_kid (R := q.1.erase q.2) hslot
      have hcNI := descMass_ball_NI_child hord hq hc
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have hIH := ih hpath.1 hi c q.2 hcu hcNI (hqv ▸ hpath.2) r' (by omega)
      rw [descMass_ball_loss]
      have hsum : descMass_ball_w G b q c * (1 - descMass_ball_R G b ord r' c) ≤
          ((descMass_ball_kids ord q).map (fun c =>
            descMass_ball_w G b q c * (1 - descMass_ball_R G b ord r' c))).sum := by
        apply List.single_le_sum
        · intro x hx
          obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hx
          have := hR1 r' c' q.2 (descMass_ball_NI_child hord hq hc')
          exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
        · exact List.mem_map.2 ⟨c, hc, rfl⟩
      have hM1 := (hrow q y hq).1
      have hek : e ^ p'.length ≤ 1 := pow_le_one₀ he0 he1
      have hw0 : 0 ≤ descMass_ball_w G b q c := Real.sqrt_nonneg _
      have hIH0 : 0 ≤ c₀ / 4 * e ^ p'.length := by positivity
      rcases (hrow q y hq).2.2 c hc with hloss | hcarry
      · have : c₀ / 4 * e ^ (p'.length + 1) ≤ c₀ / 4 := by
          have := pow_le_one₀ (n := p'.length + 1) he0 he1
          nlinarith
        nlinarith
      · have hwe : e ≤ descMass_ball_w G b q c := by
          unfold descMass_ball_w
          exact (min_le_right _ _).trans (Real.sqrt_le_sqrt hcarry)
        have : e * (c₀ / 4 * e ^ p'.length) ≤
            descMass_ball_w G b q c * (1 - descMass_ball_R G b ord r' c) :=
          mul_le_mul hwe hIH hIH0 hw0
        rw [pow_succ]
        nlinarith
    · exact hmiss q y hq u0 huy hGu hu r (by omega) _

/-- **The main claim** (potential bound by induction on the fuel): at a noninitial node `q` with
parent vertex `y`, the visit sum to `𝓑_a` is at most `A·Σ_{r≤a} R_r(q) + bt(q)`. -/
theorem descMass_ball_claim {d : ℕ} (hd0 : (d : ℝ) ≠ 0) {b : V → ℝ}
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {T : Finset V}
    {H : SimpleGraph V} {X B : Finset V} {a : ℕ}
    (hB : ∀ y, y ∈ B ↔ descMass_ball_D H X a y)
    (hrow1 : ∀ q y, descMass_ball_NI G T q y → descMass_ball_M1 G b ord q ≤ 1)
    {A : ℝ} (hA : 0 ≤ A)
    (hgood : ∀ q y, descMass_ball_NI G T q y → descMass_ball_D H X a q.2 →
      descMass_ball_NR H X a q.2 y →
        1 + descMass_ball_jb H X a q.2 ≤ A * (1 - descMass_ball_R G b ord (a + 1) q)) :
    ∀ n q y, descMass_ball_NI G T q y →
      descMass_ball_tot G d b ord B n q ≤
        A * ∑ r ∈ range (a + 1), descMass_ball_R G b ord r q + descMass_ball_bt H X a q.2 y := by
  classical
  have hR1 := descMass_ball_R_le_one hord hrow1
  intro n
  induction n with
  | zero =>
    intro q y _
    have h0 : descMass_ball_tot G d b ord B 0 q = 0 := by
      unfold descMass_ball_tot; simp [SCGen.opathsN]
    rw [h0]
    have := descMass_ball_bt_nonneg H X a q.2 y
    have : 0 ≤ ∑ r ∈ range (a + 1), descMass_ball_R G b ord r q :=
      sum_nonneg fun r _ => descMass_ball_R_nonneg G b ord r q
    positivity
  | succ n ih =>
    intro q y hq
    rw [descMass_ball_tot_succ hd0 b hord B n q]
    set L := descMass_ball_kids ord q with hL
    set S : Finset V × V → ℝ := fun c => ∑ r ∈ range (a + 1), descMass_ball_R G b ord r c
      with hSdef
    -- Σ_c w_c S(c) = S(q) − 1 + R_{a+1}(q)
    have hS : (L.map (fun c => descMass_ball_w G b q c * S c)).sum =
        S q - 1 + descMass_ball_R G b ord (a + 1) q := by
      have e1 : (L.map (fun c => descMass_ball_w G b q c * S c)).sum =
          ∑ r ∈ range (a + 1), descMass_ball_R G b ord (r + 1) q := by
        simp only [hSdef, mul_sum]
        rw [← descMass_ball_sum_list_comm]
        rfl
      rw [e1]
      have h1 := Finset.sum_range_succ' (fun r => descMass_ball_R G b ord r q) (a + 1)
      have h2 := Finset.sum_range_succ (fun r => descMass_ball_R G b ord r q) (a + 1)
      have h3 : descMass_ball_R G b ord 0 q = 1 := rfl
      simp only [hSdef]
      linarith
    -- the bad children
    have hbt : ∀ c ∈ L, descMass_ball_bt H X a c.2 q.2 ≤
        if descMass_ball_D H X a q.2 then descMass_ball_jb H X a q.2 else 0 := by
      intro c hc
      have hcq : c.2 ≠ q.2 := by
        obtain ⟨-, hmem⟩ := SCGen.mem_kids hc
        exact (((hord q.1 q.2).2 c.2).1 hmem).2.1
      unfold descMass_ball_bt
      split_ifs with h1 h2
      · linarith [(descMass_ball_bad_jb hcq h1.1 h1.2).2]
      · exact absurd (descMass_ball_bad_jb hcq h1.1 h1.2).1 h2
      · exact descMass_ball_jb_nonneg H X a q.2
      · exact le_rfl
    set J := (if descMass_ball_D H X a q.2 then descMass_ball_jb H X a q.2 else 0) with hJ
    have hJ0 : 0 ≤ J := by
      simp only [hJ]; split_ifs
      · exact descMass_ball_jb_nonneg H X a q.2
      · exact le_rfl
    have hstep : (L.map (fun c => descMass_ball_w G b q c * descMass_ball_tot G d b ord B n c)).sum
        ≤ A * (S q - 1 + descMass_ball_R G b ord (a + 1) q) + J := by
      calc (L.map (fun c => descMass_ball_w G b q c * descMass_ball_tot G d b ord B n c)).sum
          ≤ (L.map (fun c => A * (descMass_ball_w G b q c * S c) +
              descMass_ball_w G b q c * J)).sum := by
            apply List.sum_le_sum
            intro c hc
            have h1 := ih c q.2 (descMass_ball_NI_child hord hq hc)
            have h2 := hbt c hc
            have hw : 0 ≤ descMass_ball_w G b q c := Real.sqrt_nonneg _
            have : descMass_ball_w G b q c * descMass_ball_tot G d b ord B n c ≤
                descMass_ball_w G b q c * (A * S c + J) :=
              mul_le_mul_of_nonneg_left (h1.trans (by simp only [hSdef]; linarith)) hw
            linarith
        _ = A * (L.map (fun c => descMass_ball_w G b q c * S c)).sum +
              (L.map (fun c => descMass_ball_w G b q c)).sum * J := by
            rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_right]
        _ ≤ A * (S q - 1 + descMass_ball_R G b ord (a + 1) q) + J := by
            rw [hS]
            have hM : (L.map (fun c => descMass_ball_w G b q c)).sum ≤ 1 := hrow1 q y hq
            have : (L.map (fun c => descMass_ball_w G b q c)).sum * J ≤ J := by
              have := mul_le_mul_of_nonneg_right hM hJ0
              simpa only [one_mul] using this
            linarith
    have hRa := hR1 (a + 1) q y hq
    show _ ≤ A * S q + _
    by_cases hDq : descMass_ball_D H X a q.2
    · rw [if_pos ((hB q.2).2 hDq)]
      rw [if_pos hDq] at hJ
      by_cases hNR : descMass_ball_NR H X a q.2 y
      · have hbt0 : descMass_ball_bt H X a q.2 y = 0 := by
          unfold descMass_ball_bt; rw [if_neg (fun h => h.2 hNR)]
        rw [hbt0]
        have hg := hgood q y hq hDq hNR
        rw [← hJ] at hg
        nlinarith
      · have hbt1 : descMass_ball_bt H X a q.2 y = 1 + J := by
          unfold descMass_ball_bt; rw [if_pos ⟨hDq, hNR⟩, hJ]
        rw [hbt1]
        nlinarith
    · rw [if_neg (fun h => hDq ((hB q.2).1 h))]
      rw [if_neg hDq] at hJ
      have hbt0 : descMass_ball_bt H X a q.2 y = 0 := by
        unfold descMass_ball_bt; rw [if_neg (fun h => hDq h.1)]
      rw [hbt0]
      nlinarith

end claim

/-! ### Part 5: the initial node and the frozen statement -/

/-- **DESC-MASS, generic form**: on any graph of maximum degree `≤ d+1`, for activities in
`[0, λ_c]`, a subgraph `H` of `G` whose roots `X` have a `G`-neighbour outside `T`, and `B` the
`H`-ball of radius `a` around `X`, the total uninflated angular mass of the descent from `(T, x)` at
`B` is at most a constant depending only on `d` and `a`. -/
theorem descMass_ball_core {d : ℕ} (hd : 2 ≤ d) (a : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : SimpleGraph V) (X B T : Finset V) (b : V → ℝ),
      (∀ v, G.degree v ≤ d + 1) → (∀ v, 0 ≤ b v ∧ b v ≤ lamc d) →
      (∀ y u, H.Adj y u → G.Adj y u) → (∀ i ∈ X, ∃ w, w ∉ T ∧ G.Adj w i) →
      (∀ y, y ∈ B ↔ descMass_ball_D H X a y) →
      ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder G ord → ∀ x ∈ T,
        ∑ z ∈ B, angMass G d b ord T x z ≤ C := by
  have hlc := lamc_pos hd
  have hdpos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  have hp0 : (0 : ℝ) ≤ lamc d / (1 + lamc d) := by positivity
  have hp1 : lamc d / (1 + lamc d) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨s, hs, hglob0⟩ := SCAng.c5_global_b hd hp0 hp1
  obtain ⟨ρ, c₀, hρ, hc₀, hrem0⟩ := SCAng.c5t_removed_slot hd hp0 hp1
  have hglob : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) →
      (∀ i, p i ≤ lamc d / (1 + lamc d)) → SCAng.rowMean 2 (SCAng.infW d lam 0 p) ≤ 1 :=
    fun lam h0 h1 p hq0 hq1 => hglob0 2 two_pos (by linarith) lam 0 h0 h1 le_rfl p hq0 hq1
  have hrem : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) →
      (∀ i, p i ≤ lamc d / (1 + lamc d)) → ∀ i, c₀ ≤ 1 - SCAng.rowMean 2 (SCAng.infW d lam 0 p) +
        (d : ℝ)⁻¹ * SCAng.infW d lam 0 p i ^ (2 : ℝ) :=
    fun lam h0 h1 p hq0 hq1 i => hrem0 2 le_rfl hρ.le lam 0 h0 h1 le_rfl p hq0 hq1 i
  set e := min 1 (Real.sqrt (c₀ / (2 * d))) with he
  have he0 : 0 < e := lt_min one_pos (Real.sqrt_pos.2 (by positivity))
  have he1 : e ≤ 1 := min_le_left _ _
  set κ := c₀ / 4 * e ^ a with hκdef
  have hκ : 0 < κ := by positivity
  set A := ((a : ℝ) + 1) / κ with hAdef
  have hA : 0 ≤ A := by positivity
  set K := A * ((a : ℝ) + 1) + (1 + a) with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨1 + ((d : ℝ) + 1) * K, by positivity, ?_⟩
  intro V _ _ G _ H X B T b hdeg hb hHG hX hB ord hord x hx
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  have hbl : ∀ v, b v ≤ lamc d := fun v => (hb v).2
  have hrow : ∀ q y, descMass_ball_NI G T q y →
      descMass_ball_M1 G b ord q ≤ 1 ∧
      ((descMass_ball_kids ord q).length < d → descMass_ball_M1 G b ord q ≤ 1 - c₀ / 2) ∧
      (∀ c ∈ descMass_ball_kids ord q, descMass_ball_M1 G b ord q ≤ 1 - c₀ / 4 ∨
        c₀ / (2 * d) ≤ SCGen.occf G b q.1 q.2 * SCGen.occf G b c.1 c.2) :=
    fun q y hq => descMass_ball_row hd hglob hrem hdeg hb hord hq
  have hrow1 : ∀ q y, descMass_ball_NI G T q y → descMass_ball_M1 G b ord q ≤ 1 :=
    fun q y hq => (hrow q y hq).1
  have hR1 := descMass_ball_R_le_one hord hrow1
  have hgood : ∀ q y, descMass_ball_NI G T q y → descMass_ball_D H X a q.2 →
      descMass_ball_NR H X a q.2 y →
        1 + descMass_ball_jb H X a q.2 ≤ A * (1 - descMass_ball_R G b ord (a + 1) q) := by
    intro q y hq _ hNR
    obtain ⟨i, hi, p, hp, hpl, hy⟩ := hNR
    have h1 := descMass_ball_good hd hc₀ hord hdeg hrow hHG hX p hp hi q y rfl hq hy (a + 1)
      (by omega)
    have hek : e ^ a ≤ e ^ p.length := pow_le_pow_of_le_one he0.le he1 hpl
    have hκle : κ ≤ 1 - descMass_ball_R G b ord (a + 1) q :=
      le_trans (mul_le_mul_of_nonneg_left hek (by positivity)) h1
    have hjb := descMass_ball_jb_le H X a q.2
    calc 1 + descMass_ball_jb H X a q.2 ≤ (a : ℝ) + 1 := by linarith
      _ = A * κ := by rw [hAdef]; field_simp
      _ ≤ A * (1 - descMass_ball_R G b ord (a + 1) q) := mul_le_mul_of_nonneg_left hκle hA
  have hclaim := descMass_ball_claim hd0 hord hB hrow1 hA hgood
  have hsum : ∑ z ∈ B, angMass G d b ord T x z =
      descMass_ball_tot G d b ord B (T.card + 1) (T, x) := rfl
  rw [hsum, descMass_ball_tot_succ hd0 b hord B T.card (T, x)]
  have hlen := descMass_ball_len_root hdeg hord (T, x)
  have hbound : ∀ c ∈ descMass_ball_kids ord (T, x),
      descMass_ball_w G b (T, x) c * descMass_ball_tot G d b ord B T.card c ≤ K := by
    intro c hc
    have hcNI : descMass_ball_NI G T c x := descMass_ball_child hord (q := (T, x)) hx subset_rfl hc
    have h1 := hclaim T.card c x hcNI
    have hS : ∑ r ∈ range (a + 1), descMass_ball_R G b ord r c ≤ (a : ℝ) + 1 := by
      calc ∑ r ∈ range (a + 1), descMass_ball_R G b ord r c ≤ ∑ _r ∈ range (a + 1), (1 : ℝ) :=
            sum_le_sum fun r _ => hR1 r c x hcNI
        _ = (a : ℝ) + 1 := by simp
    have hbt := descMass_ball_bt_le H X a c.2 x
    have hw0 : 0 ≤ descMass_ball_w G b (T, x) c := Real.sqrt_nonneg _
    have hw1 : descMass_ball_w G b (T, x) c ≤ 1 := by
      unfold descMass_ball_w
      have o1 := descMass_ball_occ_bounds G hb0 hbl (T, x).1 (T, x).2
      have o2 := descMass_ball_occ_bounds G hb0 hbl c.1 c.2
      have hp1' : lamc d / (1 + lamc d) ≤ 1 := hp1.le
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have htot : descMass_ball_tot G d b ord B T.card c ≤ K := by
      refine h1.trans ?_
      rw [hKdef]
      nlinarith
    calc descMass_ball_w G b (T, x) c * descMass_ball_tot G d b ord B T.card c
        ≤ descMass_ball_w G b (T, x) c * K := mul_le_mul_of_nonneg_left htot hw0
      _ ≤ K := by nlinarith
  have hL := List.sum_le_card_nsmul ((descMass_ball_kids ord (T, x)).map (fun c =>
      descMass_ball_w G b (T, x) c * descMass_ball_tot G d b ord B T.card c)) K (by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    exact hbound c hc)
  rw [List.length_map, nsmul_eq_mul] at hL
  have hif : (if (T, x).2 ∈ B then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have hlen' : ((descMass_ball_kids ord (T, x)).length : ℝ) ≤ (d : ℝ) + 1 := by
    exact_mod_cast hlen
  have : ((descMass_ball_kids ord (T, x)).length : ℝ) * K ≤ ((d : ℝ) + 1) * K :=
    mul_le_mul_of_nonneg_right hlen' hK0
  linarith

/-- **[DESC-MASS]** (exterior.tex Lemma `covsum`, proof: "We claim that the total mass of visits to
`𝓑_b` is at most `C_b` for every fixed `b`"). The frozen statement `N.descMass_ball`
(`SCClkRowsNodes.lean:312`), verbatim. -/
theorem descMass_ball_proof {d : ℕ} (hd : 2 ≤ d) (a : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
      P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
        ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder P.GS ord → ∀ x ∈ T,
          ∑ z ∈ ballX P (SCGreen.barePath P u) a, angMass P.GS d b ord T x z ≤ C := by
  obtain ⟨C, hC0, hC⟩ := descMass_ball_core hd a
  refine ⟨C, hC0, ?_⟩
  intro V _ _ P t u _ T b hM ord hord x hx
  refine hC V P.GS (SCForest.exH P (SCGreen.barePath P u)) (SCForest.exX P (SCGreen.barePath P u))
    (ballX P (SCGreen.barePath P u) a) T b P.GS_degree_le hM.2 (fun y u h => h.1) ?_ ?_ ord hord
    x hx
  · intro i hi
    simp only [SCForest.exX, SCForest.extRoots, mem_filter, mem_univ, true_and] at hi
    obtain ⟨-, v, hv, hvi⟩ := hi
    refine ⟨v, fun hvT => ?_, hvi⟩
    have h := hM.1 hvT
    simp only [extV, mem_sdiff] at h
    exact h.2 hv
  · intro y
    simp [ballX, descMass_ball_D]

/-- The plan name (report §11.2). -/
theorem descMass_ball {d : ℕ} (hd : 2 ≤ d) (a : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (u : Word d t),
      P.bareLiveP t u → ∀ (T : Finset V) (b : V → ℝ), IsModel P (SCGreen.barePath P u) T b →
        ∀ ord : Finset V → V → List V, SCGen.IsSlotOrder P.GS ord → ∀ x ∈ T,
          ∑ z ∈ ballX P (SCGreen.barePath P u) a, angMass P.GS d b ord T x z ≤ C :=
  descMass_ball_proof hd a

/-- Bridge to the interface proposition used by the consumers' `may_assume`. -/
theorem descMass_ball_asStmt {d : ℕ} (hd : 2 ≤ d) : DescMassStmt d :=
  fun a => descMass_ball_proof hd a

end NP
end SCClkRows
end CritFPTAS
