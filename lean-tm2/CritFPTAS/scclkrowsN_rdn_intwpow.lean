import CritFPTAS.SCClkRowsRd
import CritFPTAS.scclkrowsN_intW_sq_le

/-!
# scclkrows plan-v2 helper node `rdn_intwpow` ([INTW-POW])

Frozen statement: `SCClkRowsRdNodes.lean:33` (`CritFPTAS.SCClkRows.N.rdn_intwpow`), proposition
`RdIntWPowStmt` (`SCClkRowsRd.lean`, §N, sha256 `6f864e4a…59b6`); signature copied from
`frozen/scclkrows/plan2/PlanSigs2.lean:23`; design report `formalization/reports/SCCLKROWS-design.md`
§14. `may_assume`: none. Node-file convention (report §11.2, §14.4): namespace
`CritFPTAS.SCClkRows.NP`, main theorem `NP.rdn_intwpow`; `NP.rdn_intwpow_proof` is the same theorem
under the name requested by the prover task; helpers prefixed `rdn_intwpow_`.

Source (clocks.md §5): "For fixed lengths and times the product of the interior factors `d p_j` on
both sides has `p_*`-power sum against nominal piece masses at most `C^{k+2}`. Drop the common
endpoint requirement, sum in the forward direction on each arm and apply (C5) omitting endpoint
steps"; (C5): "`E_i(e^{h min(t,1)} d√(p p_i))^{p_*} ≤ 1`".

## Constants (P16 rule 1: chosen before the graph, depending on `d` only)

`p = p_*` from `SCAng.c5t_inflated hd` at `p̄ = λ_c/(1+λ_c)` (so `p > 2`), `c = p·scH d`,
`C = (d+1)·d^p·e^{2 p scH d}`.

## Proof

Write `p(q)` for the occupancy of a descent node `q = (T_h, v_h)` at the discounted activities
`b e^{-τ}`, `J(Γ) = ∏_{q ∈ Γ.dropLast} d p(q)` (`intW_sq_le_J`; for `|Γ| = l`,
`d^l intW(Γ) = J(Γ)`), `m = min(τ,1)` and `ρ = e^{-p scH m}`.

1. **Row inequality at exponent `p`** (`rdn_intwpow_row`). At a node `(R, v)` with at most `d`
   slots, `Σ_{children q} d⁻¹ (d √(p(R,v) p(q)))^p ≤ ρ`: the parent occupancy is `parentOcc` of
   the padded child occupancies (`intW_sq_le_parentOcc`), and `SCAng.c5t_inflated` gives
   `d⁻¹ Σ_i (e^{scH m} d √(P p_i))^p ≤ 1`; `(e^{scH m} w)^p = e^{p scH m} w^p` (`Real.mul_rpow`,
   `Real.exp_mul`).
2. **Interior telescoping** (`rdn_intwpow_mid`, induction on the fuel of `SCGen.opathsN`). Below
   the root (every child node has at most `d` slots, `intW_sq_le_len_kid`), for every `j`,
   `Σ_z Σ_{Γ from (R,v) to z, |Γ| = j+1} √p(R,v)^p · d^{-(j+1)} · J(Γ)^p ≤ ρ^j`: for `j = 0` the
   sum is at most `d · 1 · d⁻¹`; for `j = i+1`, `J(q::Γ') = d p(q) J(Γ')` splits off the row factor
   `d⁻¹(d√(p(R,v)p(q)))^p` (`rdn_intwpow_split`: `p(q)^p = √p(q)^p √p(q)^p`). This is the
   telescoping `d^l intW = d√(p_1 p_{l−1}) ∏_{j=2}^{l−1} d√(p_{j−1}p_j)` of the source; the endpoint
   factors `√p(start)^p, √p(last)^p ≤ 1` are the "omitted endpoint steps".
3. **Root** (`rdn_intwpow_root`). At the root (`≤ d+1` slots),
   `Σ_z Σ_{|Γ| = l} d^{-l} J(Γ)^p ≤ (d+1) d^p e^{2p scH} ρ^l`, by hand for `l = 0` (only `Γ = []`,
   `J = 1`) and `l = 1` (`J([q]) = 1`, at most `(d+1)/d`), and for `l = i+2` from step 2 at each
   child (first step `d⁻¹ d^p √p(q)^p ≤ d^p`), with `e^{2p scH} ρ² ≥ 1`.
4. **The node** (`rdn_intwpow_proof`): the filtered path sum of the statement is the root sum of
   step 3 at fuel `|T| + 1` (`intW_sq_le_sum_filter`, `d^l · d^{-l} = 1`), and
   `ρ^l = e^{-c m l}` (`Real.exp_nat_mul`).

Reuse (exact names): from the sorry-free round-1 node `scclkrowsN_intW_sq_le.lean` (sha256
`52dad788…5c06`): `intW_sq_le_sum_filter`, `intW_sq_le_sum_comm`, `intW_sq_le_sum_fin_pad`,
`intW_sq_le_sum_const`, `intW_sq_le_step_le`, `intW_sq_le_len0`, `intW_sq_le_occ_bd`,
`intW_sq_le_bDisc`, `intW_sq_le_parentOcc`, `intW_sq_le_J`, `intW_sq_le_J_single`,
`intW_sq_le_J_cons`, `intW_sq_le_intW_eq`, `intW_sq_le_len_le_deg`, `intW_sq_le_len_kid`, and the
proof skeletons of `intW_sq_le_row`, `intW_sq_le_mid`, `intW_sq_le_root` (exponent `2` there,
exponent `p_*` here); root: `SCAng.c5t_inflated`, `SCAng.rowMean`, `SCAng.angW`, `SCAng.scH`,
`SCAng.scH_pos`, `CritFPTAS.parentOcc`, `CritFPTAS.lamc_pos`, `SCGen.opathsN`, `SCGen.opaths`,
`SCGen.kids`, `SCGen.length_kids`, `SCGen.occf_of_notMem`; Mathlib `Real.mul_rpow`,
`Real.rpow_nonneg`, `Real.rpow_le_one`, `Real.one_le_rpow`, `Real.zero_rpow`, `Real.exp_mul`,
`Real.exp_nat_mul`, `Real.sqrt_mul`, `Real.mul_self_sqrt`, `Real.sqrt_le_one`, `List.prod_nonneg`,
`List.sum_le_sum`, `List.sum_map_mul_left`, `List.sum_map_mul_right`,
`one_le_mul_of_one_le_of_one_le`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

/-- The conclusion of `SCAng.c5t_inflated` at `p̄ = λ_c/(1+λ_c)` and exponent `p` (the (C5) row
inequality "`E_i(e^{h min(t,1)} d√(p p_i))^{p_*} ≤ 1`"), as a hypothesis of the helper lemmas. -/
def rdn_intwpow_C5 (d : ℕ) (p : ℝ) : Prop :=
  ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
    ∀ q : Fin d → ℝ, (∀ i, 0 ≤ q i) → (∀ i, q i ≤ lamc d / (1 + lamc d)) →
      SCAng.rowMean p (fun i => Real.exp (SCAng.scH d * min t 1) *
        SCAng.angW d (lam * Real.exp (-t)) q i) ≤ 1

/-! ### Scalar identities -/

/-- The interior step: `√P^p d^{-(k+1)} (d q J)^p = [d⁻¹(d√(Pq))^p]·[√q^p d^{-k} J^p]`. -/
theorem rdn_intwpow_split {d P q J p : ℝ} (hd : 0 ≤ d) (hP : 0 ≤ P) (hq : 0 ≤ q) (hJ : 0 ≤ J)
    (k : ℕ) :
    Real.sqrt P ^ p * (d⁻¹) ^ (k + 1) * (d * q * J) ^ p =
      (d⁻¹ * (d * Real.sqrt (P * q)) ^ p) * (Real.sqrt q ^ p * (d⁻¹) ^ k * J ^ p) := by
  have e1 : (d * q * J) ^ p = d ^ p * q ^ p * J ^ p := by
    rw [Real.mul_rpow (mul_nonneg hd hq) hJ, Real.mul_rpow hd hq]
  have e2 : (d * Real.sqrt (P * q)) ^ p = d ^ p * Real.sqrt P ^ p * Real.sqrt q ^ p := by
    rw [Real.sqrt_mul hP, ← mul_assoc,
      Real.mul_rpow (mul_nonneg hd (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _),
      Real.mul_rpow hd (Real.sqrt_nonneg _)]
  have e3 : q ^ p = Real.sqrt q ^ p * Real.sqrt q ^ p := by
    rw [← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.mul_self_sqrt hq]
  rw [e1, e2, e3, pow_succ]
  ring

/-- The first step at the root: `d^{-(k+1)} (d q J)^p = [d⁻¹ d^p √q^p]·[√q^p d^{-k} J^p]`. -/
theorem rdn_intwpow_split_root {d q J p : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) (hJ : 0 ≤ J) (k : ℕ) :
    (d⁻¹) ^ (k + 1) * (d * q * J) ^ p =
      (d⁻¹ * d ^ p * Real.sqrt q ^ p) * (Real.sqrt q ^ p * (d⁻¹) ^ k * J ^ p) := by
  have e1 : (d * q * J) ^ p = d ^ p * q ^ p * J ^ p := by
    rw [Real.mul_rpow (mul_nonneg hd hq) hJ, Real.mul_rpow hd hq]
  have e3 : q ^ p = Real.sqrt q ^ p * Real.sqrt q ^ p := by
    rw [← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.mul_self_sqrt hq]
  rw [e1, e3, pow_succ]
  ring

/-! ### The row inequality at exponent `p` -/

section rows

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The (C5) row inequality at exponent `p`, at a descent node with at most `d` slots:**
`Σ_{children q} d⁻¹ (d √(p(R,v) p(q)))^p ≤ e^{-p scH min(τ,1)}` at the discounted activities. -/
theorem rdn_intwpow_row {d : ℕ} (hd : 2 ≤ d) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d)
    {τ : ℝ} (hτ : 0 ≤ τ) {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {p : ℝ} (hp : 0 < p) (hc5 : rdn_intwpow_C5 d p)
    (R : Finset V) (v : V) (hlen : (ord R v).length ≤ d) :
    ((SCGen.kids (R.erase v) (ord R v)).map (fun q => (d : ℝ)⁻¹ *
        ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v *
          SCGen.occf G (bDisc b τ) q.1 q.2)) ^ p)).sum ≤
      Real.exp (-(p * SCAng.scH d * min τ 1)) := by
  have hb' := intW_sq_le_bDisc hb hτ
  by_cases hv : v ∈ R
  swap
  · rw [SCGen.occf_of_notMem (bDisc b τ) hv]
    simp only [zero_mul, Real.sqrt_zero, mul_zero, Real.zero_rpow hp.ne', List.map_const',
      List.sum_replicate, smul_zero]
    positivity
  have hlc := lamc_pos hd
  have hpbar0 : 0 ≤ lamc d / (1 + lamc d) := by positivity
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hLlen : (SCGen.kids (R.erase v) (ord R v)).length ≤ d := by
    rw [SCGen.length_kids]; exact hlen
  have hp0 : ∀ i : Fin d, 0 ≤ (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
      (fun q => SCGen.occf G (bDisc b τ) q.1 q.2)).getD 0 := by
    intro i
    cases (SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]? with
    | none => simp
    | some q => simpa using (intW_sq_le_occ_bd hd hb' q.1 q.2).1
  have hp1 : ∀ i : Fin d, (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
      (fun q => SCGen.occf G (bDisc b τ) q.1 q.2)).getD 0 ≤ lamc d / (1 + lamc d) := by
    intro i
    cases (SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]? with
    | none => simpa using hpbar0
    | some q => simpa using (intW_sq_le_occ_bd hd hb' q.1 q.2).2
  have h1 := hc5 (b v) τ (hb v).1 (hb v).2 hτ _ hp0 hp1
  have hP : parentOcc (b v * Real.exp (-τ)) (fun i : Fin d =>
      (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
        (fun q => SCGen.occf G (bDisc b τ) q.1 q.2)).getD 0) = SCGen.occf G (bDisc b τ) R v :=
    intW_sq_le_parentOcc hd hb' hord hv hlen
  unfold SCAng.rowMean SCAng.angW at h1
  rw [hP] at h1
  have hterm : ∀ i : Fin d, (Real.exp (SCAng.scH d * min τ 1) *
      ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v *
        (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
          (fun q => SCGen.occf G (bDisc b τ) q.1 q.2)).getD 0))) ^ p =
      Real.exp (p * SCAng.scH d * min τ 1) * ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v *
        (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
          (fun q => SCGen.occf G (bDisc b τ) q.1 q.2)).getD 0)) ^ p := by
    intro i
    rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
    congr 2
    ring
  simp_rw [hterm] at h1
  have hpad : (d : ℝ)⁻¹ * ∑ i : Fin d, ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v *
        (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
          (fun q => SCGen.occf G (bDisc b τ) q.1 q.2)).getD 0)) ^ p =
      ((SCGen.kids (R.erase v) (ord R v)).map (fun q => (d : ℝ)⁻¹ *
        ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v *
          SCGen.occf G (bDisc b τ) q.1 q.2)) ^ p)).sum := by
    rw [Finset.mul_sum, ← intW_sq_le_sum_fin_pad _ _ hLlen]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases (SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]? with
    | none => simp [Real.zero_rpow hp.ne']
    | some q => simp
  have h2 : Real.exp (p * SCAng.scH d * min τ 1) *
      ((SCGen.kids (R.erase v) (ord R v)).map (fun q => (d : ℝ)⁻¹ *
        ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v *
          SCGen.occf G (bDisc b τ) q.1 q.2)) ^ p)).sum ≤ 1 := by
    rw [← hpad]
    refine le_trans (le_of_eq ?_) h1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  generalize ((SCGen.kids (R.erase v) (ord R v)).map (fun q => (d : ℝ)⁻¹ *
        ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v *
          SCGen.occf G (bDisc b τ) q.1 q.2)) ^ p)).sum = S at h2 ⊢
  have hX : Real.exp (-(p * SCAng.scH d * min τ 1)) * Real.exp (p * SCAng.scH d * min τ 1) = 1 := by
    rw [← Real.exp_add]; simp
  calc S = Real.exp (-(p * SCAng.scH d * min τ 1)) *
        (Real.exp (p * SCAng.scH d * min τ 1) * S) := by rw [← mul_assoc, hX, one_mul]
    _ ≤ Real.exp (-(p * SCAng.scH d * min τ 1)) * 1 :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := mul_one _

end rows

/-! ### The interior telescoping and the root sum at exponent `p` -/

section tele

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem rdn_intwpow_J_nonneg {d : ℕ} (hd : 2 ≤ d) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (Γ : List (Finset V × V)) :
    0 ≤ intW_sq_le_J G d b Γ := by
  unfold intW_sq_le_J
  refine List.prod_nonneg fun a ha => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
  exact mul_nonneg (Nat.cast_nonneg d) (intW_sq_le_occ_bd (G := G) hd hb q.1 q.2).1

theorem rdn_intwpow_sqrt_occ_le {d : ℕ} (hd : 2 ≤ d) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {p : ℝ} (hp : 0 < p) (R : Finset V) (v : V) :
    0 ≤ Real.sqrt (SCGen.occf G b R v) ^ p ∧ Real.sqrt (SCGen.occf G b R v) ^ p ≤ 1 := by
  have h := intW_sq_le_occ_bd (G := G) hd hb R v
  have hP1 : SCGen.occf G b R v ≤ 1 :=
    h.2.trans (by rw [div_le_one (by linarith [lamc_pos hd])]; linarith)
  refine ⟨Real.rpow_nonneg (Real.sqrt_nonneg _) _,
    Real.rpow_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hP1) hp.le⟩

/-- **Interior telescoping** (below the root): for every `j`,
`Σ_z Σ_{|Γ| = j+1} √p(R,v)^p d^{-(j+1)} J(Γ)^p ≤ ρ^j`, `ρ = e^{-p scH min(τ,1)}`. -/
theorem rdn_intwpow_mid {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {τ : ℝ} (hτ : 0 ≤ τ) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) {p : ℝ} (hp : 0 < p) (hc5 : rdn_intwpow_C5 d p) :
    ∀ (n : ℕ) (R : Finset V) (v : V),
      (∃ r : Finset V × V, (R, v) ∈ SCGen.kids (r.1.erase r.2) (ord r.1 r.2)) → ∀ j : ℕ,
      ∑ z, ((SCGen.opathsN ord n R v z).map (fun Γ => if Γ.length = j + 1 then
          Real.sqrt (SCGen.occf G (bDisc b τ) R v) ^ p * ((d : ℝ)⁻¹) ^ (j + 1) *
            intW_sq_le_J G d (bDisc b τ) Γ ^ p else 0)).sum ≤
        Real.exp (-(p * SCAng.scH d * min τ 1)) ^ j := by
  have hb' := intW_sq_le_bDisc hb hτ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hρ0 : 0 ≤ Real.exp (-(p * SCAng.scH d * min τ 1)) := (Real.exp_pos _).le
  have hJ0 : ∀ Γ, 0 ≤ intW_sq_le_J G d (bDisc b τ) Γ := rdn_intwpow_J_nonneg hd hb'
  intro n
  induction n with
  | zero =>
    intro R v _ j
    simp only [SCGen.opathsN, List.map_nil, List.sum_nil, Finset.sum_const_zero]
    exact pow_nonneg hρ0 j
  | succ n ih =>
    intro R v hkid j
    have hlen : (ord R v).length ≤ d := intW_sq_le_len_kid hord hdeg hkid
    have hP0 := intW_sq_le_occ_bd (G := G) hd hb' R v
    have hsP := rdn_intwpow_sqrt_occ_le (G := G) hd hb' hp R v
    have hW0 : (fun Γ : List (Finset V × V) => if Γ.length = j + 1 then
        Real.sqrt (SCGen.occf G (bDisc b τ) R v) ^ p * ((d : ℝ)⁻¹) ^ (j + 1) *
          intW_sq_le_J G d (bDisc b τ) Γ ^ p else 0) [] = 0 := by simp
    have hWnn : ∀ Γ : List (Finset V × V), 0 ≤ (fun Γ : List (Finset V × V) =>
        if Γ.length = j + 1 then Real.sqrt (SCGen.occf G (bDisc b τ) R v) ^ p *
          ((d : ℝ)⁻¹) ^ (j + 1) * intW_sq_le_J G d (bDisc b τ) Γ ^ p else 0) Γ := fun Γ => by
      simp only
      split_ifs
      · exact mul_nonneg (mul_nonneg hsP.1 (by positivity)) (Real.rpow_nonneg (hJ0 Γ) _)
      · exact le_rfl
    refine le_trans (Finset.sum_le_sum fun z _ =>
      intW_sq_le_step_le ord _ hW0 hWnn n R v z) ?_
    rw [intW_sq_le_sum_comm]
    cases j with
    | zero =>
      have hq : ∀ q : Finset V × V, (∑ z, ((SCGen.opathsN ord n q.1 q.2 z).map
          (fun Γ' => if (q :: Γ').length = 0 + 1 then
            Real.sqrt (SCGen.occf G (bDisc b τ) R v) ^ p * ((d : ℝ)⁻¹) ^ (0 + 1) *
              intW_sq_le_J G d (bDisc b τ) (q :: Γ') ^ p else 0)).sum) ≤
            Real.sqrt (SCGen.occf G (bDisc b τ) R v) ^ p * (d : ℝ)⁻¹ := by
        intro q
        have e : (fun Γ' : List (Finset V × V) => if (q :: Γ').length = 0 + 1 then
            Real.sqrt (SCGen.occf G (bDisc b τ) R v) ^ p * ((d : ℝ)⁻¹) ^ (0 + 1) *
              intW_sq_le_J G d (bDisc b τ) (q :: Γ') ^ p else 0) =
            (fun Γ' => if Γ'.length = 0 then
              Real.sqrt (SCGen.occf G (bDisc b τ) R v) ^ p * (d : ℝ)⁻¹ else 0) := by
          funext Γ'
          by_cases h : Γ'.length = 0
          · rw [List.length_eq_zero_iff.1 h, intW_sq_le_J_single]; simp
          · rw [if_neg (by simpa using h), if_neg h]
        rw [e]
        exact intW_sq_le_len0 ord (mul_nonneg hsP.1 (by positivity)) n q.1 q.2
      calc ((SCGen.kids (R.erase v) (ord R v)).map _).sum
          ≤ ((SCGen.kids (R.erase v) (ord R v)).map
              (fun _ => Real.sqrt (SCGen.occf G (bDisc b τ) R v) ^ p * (d : ℝ)⁻¹)).sum :=
            List.sum_le_sum fun q _ => hq q
        _ = (SCGen.kids (R.erase v) (ord R v)).length *
              (Real.sqrt (SCGen.occf G (bDisc b τ) R v) ^ p * (d : ℝ)⁻¹) :=
            intW_sq_le_sum_const _ _
        _ ≤ (d : ℝ) * (1 * (d : ℝ)⁻¹) := by
            rw [SCGen.length_kids]
            refine mul_le_mul (by exact_mod_cast hlen) ?_ (mul_nonneg hsP.1 (by positivity))
              (by positivity)
            exact mul_le_mul_of_nonneg_right hsP.2 (by positivity)
        _ = Real.exp (-(p * SCAng.scH d * min τ 1)) ^ 0 := by
            rw [pow_zero, one_mul, mul_inv_cancel₀ hdpos.ne']
    | succ i =>
      have hq : ∀ q ∈ SCGen.kids (R.erase v) (ord R v),
          (∑ z, ((SCGen.opathsN ord n q.1 q.2 z).map
            (fun Γ' => if (q :: Γ').length = i + 1 + 1 then
              Real.sqrt (SCGen.occf G (bDisc b τ) R v) ^ p * ((d : ℝ)⁻¹) ^ (i + 1 + 1) *
                intW_sq_le_J G d (bDisc b τ) (q :: Γ') ^ p else 0)).sum) ≤
            ((d : ℝ)⁻¹ * ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v *
              SCGen.occf G (bDisc b τ) q.1 q.2)) ^ p) *
              Real.exp (-(p * SCAng.scH d * min τ 1)) ^ i := by
        intro q hqk
        have hq0 := (intW_sq_le_occ_bd (G := G) hd hb' q.1 q.2).1
        have e : (fun Γ' : List (Finset V × V) => if (q :: Γ').length = i + 1 + 1 then
            Real.sqrt (SCGen.occf G (bDisc b τ) R v) ^ p * ((d : ℝ)⁻¹) ^ (i + 1 + 1) *
              intW_sq_le_J G d (bDisc b τ) (q :: Γ') ^ p else 0) =
            (fun Γ' => ((d : ℝ)⁻¹ * ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v *
              SCGen.occf G (bDisc b τ) q.1 q.2)) ^ p) * (if Γ'.length = i + 1 then
                Real.sqrt (SCGen.occf G (bDisc b τ) q.1 q.2) ^ p * ((d : ℝ)⁻¹) ^ (i + 1) *
                  intW_sq_le_J G d (bDisc b τ) Γ' ^ p else 0)) := by
          funext Γ'
          by_cases h : Γ'.length = i + 1
          · have hne : Γ' ≠ [] := by
              intro h'; rw [h'] at h; simp at h
            rw [if_pos (by simp [h]), if_pos h, intW_sq_le_J_cons d _ q hne]
            exact rdn_intwpow_split hdpos.le hP0.1 hq0 (hJ0 Γ') (i + 1)
          · rw [if_neg (by simpa using h), if_neg h, mul_zero]
        rw [e]
        simp_rw [List.sum_map_mul_left]
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (ih q.1 q.2 ⟨(R, v), by simpa using hqk⟩ i) ?_
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
      calc ((SCGen.kids (R.erase v) (ord R v)).map _).sum
          ≤ ((SCGen.kids (R.erase v) (ord R v)).map
              (fun q => ((d : ℝ)⁻¹ * ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v *
                SCGen.occf G (bDisc b τ) q.1 q.2)) ^ p) *
                  Real.exp (-(p * SCAng.scH d * min τ 1)) ^ i)).sum := List.sum_le_sum hq
        _ = ((SCGen.kids (R.erase v) (ord R v)).map
              (fun q => (d : ℝ)⁻¹ * ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v *
                SCGen.occf G (bDisc b τ) q.1 q.2)) ^ p)).sum *
                  Real.exp (-(p * SCAng.scH d * min τ 1)) ^ i := List.sum_map_mul_right _ _ _
        _ ≤ Real.exp (-(p * SCAng.scH d * min τ 1)) *
              Real.exp (-(p * SCAng.scH d * min τ 1)) ^ i :=
            mul_le_mul_of_nonneg_right (rdn_intwpow_row hd hb hτ hord hp hc5 R v hlen)
              (pow_nonneg hρ0 i)
        _ = Real.exp (-(p * SCAng.scH d * min τ 1)) ^ (i + 1) := by ring

/-- **Root sum**: `Σ_z Σ_{|Γ| = l} d^{-l} J(Γ)^p ≤ (d+1) d^p e^{2p scH} ρ^l`. -/
theorem rdn_intwpow_root {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {τ : ℝ} (hτ : 0 ≤ τ) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) {p : ℝ} (hp : 0 < p) (hc5 : rdn_intwpow_C5 d p)
    (n : ℕ) (T : Finset V) (x : V) (l : ℕ) :
    ∑ z, ((SCGen.opathsN ord (n + 1) T x z).map (fun Γ => if Γ.length = l then
        ((d : ℝ)⁻¹) ^ l * intW_sq_le_J G d (bDisc b τ) Γ ^ p else 0)).sum ≤
      ((d : ℝ) + 1) * (d : ℝ) ^ p * Real.exp (2 * p * SCAng.scH d) *
        Real.exp (-(p * SCAng.scH d * min τ 1)) ^ l := by
  have hb' := intW_sq_le_bDisc hb hτ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hh := SCAng.scH_pos hd
  have hJ0 : ∀ Γ, 0 ≤ intW_sq_le_J G d (bDisc b τ) Γ := rdn_intwpow_J_nonneg hd hb'
  have hm0 : 0 ≤ min τ 1 := le_min hτ zero_le_one
  have hm1 : min τ 1 ≤ 1 := min_le_right _ _
  have hph : 0 ≤ p * SCAng.scH d := mul_nonneg hp.le hh.le
  have hρ0 : 0 ≤ Real.exp (-(p * SCAng.scH d * min τ 1)) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-(p * SCAng.scH d * min τ 1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg hph hm0
    linarith
  have hEρ : 1 ≤ Real.exp (2 * p * SCAng.scH d) * Real.exp (-(p * SCAng.scH d * min τ 1)) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.one_le_exp_iff]
    push_cast
    nlinarith
  have hEρ1 : 1 ≤ Real.exp (2 * p * SCAng.scH d) * Real.exp (-(p * SCAng.scH d * min τ 1)) := by
    have h2 : Real.exp (-(p * SCAng.scH d * min τ 1)) ^ 2 ≤
        Real.exp (-(p * SCAng.scH d * min τ 1)) := by nlinarith
    nlinarith [Real.exp_pos (2 * p * SCAng.scH d)]
  have hE1 : 1 ≤ Real.exp (2 * p * SCAng.scH d) := Real.one_le_exp_iff.2 (by linarith)
  have hdp1 : 1 ≤ (d : ℝ) ^ p := Real.one_le_rpow (by linarith) hp.le
  have hdp0 : 0 ≤ (d : ℝ) ^ p := Real.rpow_nonneg hdpos.le p
  have hroot : (ord T x).length ≤ d + 1 := (intW_sq_le_len_le_deg hord T x).trans (hdeg x)
  cases l with
  | zero =>
    have e : (fun Γ : List (Finset V × V) => if Γ.length = 0 then
        ((d : ℝ)⁻¹) ^ 0 * intW_sq_le_J G d (bDisc b τ) Γ ^ p else 0) =
        (fun Γ => if Γ.length = 0 then (1 : ℝ) else 0) := by
      funext Γ
      by_cases h : Γ.length = 0
      · rw [List.length_eq_zero_iff.1 h]; simp [intW_sq_le_J]
      · simp [h]
    rw [e]
    refine (intW_sq_le_len0 ord zero_le_one (n + 1) T x).trans ?_
    rw [pow_zero, mul_one]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) hdp1) hE1
  | succ j =>
    have hW0 : (fun Γ : List (Finset V × V) => if Γ.length = j + 1 then
        ((d : ℝ)⁻¹) ^ (j + 1) * intW_sq_le_J G d (bDisc b τ) Γ ^ p else 0) [] = 0 := by simp
    have hWnn : ∀ Γ : List (Finset V × V), 0 ≤ (fun Γ : List (Finset V × V) =>
        if Γ.length = j + 1 then ((d : ℝ)⁻¹) ^ (j + 1) * intW_sq_le_J G d (bDisc b τ) Γ ^ p
          else 0) Γ :=
      fun Γ => by
        simp only
        split_ifs
        · exact mul_nonneg (by positivity) (Real.rpow_nonneg (hJ0 Γ) _)
        · exact le_rfl
    refine le_trans (Finset.sum_le_sum fun z _ =>
      intW_sq_le_step_le ord _ hW0 hWnn n T x z) ?_
    rw [intW_sq_le_sum_comm]
    cases j with
    | zero =>
      have hq : ∀ q : Finset V × V, (∑ z, ((SCGen.opathsN ord n q.1 q.2 z).map
          (fun Γ' => if (q :: Γ').length = 0 + 1 then
            ((d : ℝ)⁻¹) ^ (0 + 1) * intW_sq_le_J G d (bDisc b τ) (q :: Γ') ^ p else 0)).sum) ≤
            (d : ℝ)⁻¹ := by
        intro q
        have e : (fun Γ' : List (Finset V × V) => if (q :: Γ').length = 0 + 1 then
            ((d : ℝ)⁻¹) ^ (0 + 1) * intW_sq_le_J G d (bDisc b τ) (q :: Γ') ^ p else 0) =
            (fun Γ' => if Γ'.length = 0 then (d : ℝ)⁻¹ else 0) := by
          funext Γ'
          by_cases h : Γ'.length = 0
          · rw [List.length_eq_zero_iff.1 h, intW_sq_le_J_single]; simp
          · rw [if_neg (by simpa using h), if_neg h]
        rw [e]
        exact intW_sq_le_len0 ord (by positivity) n q.1 q.2
      calc ((SCGen.kids (T.erase x) (ord T x)).map _).sum
          ≤ ((SCGen.kids (T.erase x) (ord T x)).map (fun _ => (d : ℝ)⁻¹)).sum :=
            List.sum_le_sum fun q _ => hq q
        _ = (SCGen.kids (T.erase x) (ord T x)).length * (d : ℝ)⁻¹ := intW_sq_le_sum_const _ _
        _ ≤ ((d : ℝ) + 1) * 1 := by
            rw [SCGen.length_kids]
            refine mul_le_mul (by exact_mod_cast hroot) ?_ (by positivity) (by positivity)
            rw [inv_le_one₀ hdpos]; linarith
        _ ≤ ((d : ℝ) + 1) * ((d : ℝ) ^ p * (Real.exp (2 * p * SCAng.scH d) *
              Real.exp (-(p * SCAng.scH d * min τ 1)))) :=
            mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hdp1 hEρ1) (by positivity)
        _ = ((d : ℝ) + 1) * (d : ℝ) ^ p * Real.exp (2 * p * SCAng.scH d) *
              Real.exp (-(p * SCAng.scH d * min τ 1)) ^ (0 + 1) := by ring
    | succ i =>
      have hq : ∀ q ∈ SCGen.kids (T.erase x) (ord T x),
          (∑ z, ((SCGen.opathsN ord n q.1 q.2 z).map
            (fun Γ' => if (q :: Γ').length = i + 1 + 1 then
              ((d : ℝ)⁻¹) ^ (i + 1 + 1) * intW_sq_le_J G d (bDisc b τ) (q :: Γ') ^ p
                else 0)).sum) ≤
            (d : ℝ) ^ p * Real.exp (-(p * SCAng.scH d * min τ 1)) ^ i := by
        intro q hqk
        have hoq := intW_sq_le_occ_bd (G := G) hd hb' q.1 q.2
        have hsq := rdn_intwpow_sqrt_occ_le (G := G) hd hb' hp q.1 q.2
        have e : (fun Γ' : List (Finset V × V) => if (q :: Γ').length = i + 1 + 1 then
            ((d : ℝ)⁻¹) ^ (i + 1 + 1) * intW_sq_le_J G d (bDisc b τ) (q :: Γ') ^ p else 0) =
            (fun Γ' => ((d : ℝ)⁻¹ * (d : ℝ) ^ p *
              Real.sqrt (SCGen.occf G (bDisc b τ) q.1 q.2) ^ p) * (if Γ'.length = i + 1 then
                Real.sqrt (SCGen.occf G (bDisc b τ) q.1 q.2) ^ p * ((d : ℝ)⁻¹) ^ (i + 1) *
                  intW_sq_le_J G d (bDisc b τ) Γ' ^ p else 0)) := by
          funext Γ'
          by_cases h : Γ'.length = i + 1
          · have hne : Γ' ≠ [] := by
              intro h'; rw [h'] at h; simp at h
            rw [if_pos (by simp [h]), if_pos h, intW_sq_le_J_cons d _ q hne]
            exact rdn_intwpow_split_root hdpos.le hoq.1 (hJ0 Γ') (i + 1)
          · rw [if_neg (by simpa using h), if_neg h, mul_zero]
        rw [e]
        simp_rw [List.sum_map_mul_left]
        rw [← Finset.mul_sum]
        have hmid := rdn_intwpow_mid hd hdeg hb hτ hord hp hc5 n q.1 q.2
          ⟨(T, x), by simpa using hqk⟩ i
        have hc0 : 0 ≤ (d : ℝ)⁻¹ * (d : ℝ) ^ p *
            Real.sqrt (SCGen.occf G (bDisc b τ) q.1 q.2) ^ p :=
          mul_nonneg (mul_nonneg (by positivity) hdp0) hsq.1
        have hinv : (d : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one₀ hdpos]; linarith
        calc (d : ℝ)⁻¹ * (d : ℝ) ^ p * Real.sqrt (SCGen.occf G (bDisc b τ) q.1 q.2) ^ p * _
            ≤ (d : ℝ)⁻¹ * (d : ℝ) ^ p * Real.sqrt (SCGen.occf G (bDisc b τ) q.1 q.2) ^ p *
                Real.exp (-(p * SCAng.scH d * min τ 1)) ^ i :=
              mul_le_mul_of_nonneg_left hmid hc0
          _ ≤ (1 * (d : ℝ) ^ p * 1) * Real.exp (-(p * SCAng.scH d * min τ 1)) ^ i := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 i)
              exact mul_le_mul (mul_le_mul_of_nonneg_right hinv hdp0) hsq.2 hsq.1
                (by positivity)
          _ = (d : ℝ) ^ p * Real.exp (-(p * SCAng.scH d * min τ 1)) ^ i := by ring
      calc ((SCGen.kids (T.erase x) (ord T x)).map _).sum
          ≤ ((SCGen.kids (T.erase x) (ord T x)).map
              (fun _ => (d : ℝ) ^ p * Real.exp (-(p * SCAng.scH d * min τ 1)) ^ i)).sum :=
            List.sum_le_sum hq
        _ = (SCGen.kids (T.erase x) (ord T x)).length *
              ((d : ℝ) ^ p * Real.exp (-(p * SCAng.scH d * min τ 1)) ^ i) :=
            intW_sq_le_sum_const _ _
        _ ≤ ((d : ℝ) + 1) * ((d : ℝ) ^ p * Real.exp (-(p * SCAng.scH d * min τ 1)) ^ i) := by
            rw [SCGen.length_kids]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hroot)
              (mul_nonneg hdp0 (pow_nonneg hρ0 i))
        _ ≤ ((d : ℝ) + 1) * ((d : ℝ) ^ p * Real.exp (-(p * SCAng.scH d * min τ 1)) ^ i) *
              (Real.exp (2 * p * SCAng.scH d) * Real.exp (-(p * SCAng.scH d * min τ 1)) ^ 2) :=
            le_mul_of_one_le_right (mul_nonneg (by positivity)
              (mul_nonneg hdp0 (pow_nonneg hρ0 i))) hEρ
        _ = ((d : ℝ) + 1) * (d : ℝ) ^ p * Real.exp (2 * p * SCAng.scH d) *
              Real.exp (-(p * SCAng.scH d * min τ 1)) ^ (i + 1 + 1) := by ring

end tele

/-! ### The node -/

/-- **[INTW-POW]** helper (clocks.md §5: "For fixed lengths and times the product of the interior
factors `d p_j` on both sides has `p_*`-power sum against nominal piece masses at most `C^{k+2}`.
Drop the common endpoint requirement, sum in the forward direction on each arm and apply (C5)
omitting endpoint steps"; (C5): "`E_i(e^{h min(t,1)} d√(p p_i))^{p_*} ≤ 1`"). With
`ρ(Γ) = d^{|Γ|} intW(Γ) = ∏_{interior} d p_j`,
`Σ_z Σ_{Γ : x → z, |Γ| = l} d^{-l} ρ(Γ)^p ≤ C e^{-c min(τ,1) l}` for `p = p_* > 2`,
`c = p_*·scH d`, `C = (d+1)d^{p_*}e^{2p_* scH d}`. -/
theorem rdn_intwpow_proof {d : ℕ} (hd : 2 ≤ d) : RdIntWPowStmt d := by
  have hlc := lamc_pos hd
  have hpbar0 : 0 ≤ lamc d / (1 + lamc d) := by positivity
  have hpbar1 : lamc d / (1 + lamc d) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨p, hp2, hc5⟩ := SCAng.c5t_inflated hd hpbar0 hpbar1
  have hp : 0 < p := by linarith
  have hh := SCAng.scH_pos hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  refine ⟨p, p * SCAng.scH d, ((d : ℝ) + 1) * (d : ℝ) ^ p * Real.exp (2 * p * SCAng.scH d),
    hp2, mul_pos hp hh,
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hdpos.le p)) (Real.exp_pos _).le, ?_⟩
  intro V _ _ G _ hdeg κ x hκ l
  obtain ⟨-, hb, hτ, hord⟩ := hκ
  have hexp : Real.exp (-(p * SCAng.scH d * min κ.τ 1 * l)) =
      Real.exp (-(p * SCAng.scH d * min κ.τ 1)) ^ l := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hexp]
  refine Eq.trans_le ?_ (rdn_intwpow_root hd hdeg hb hτ hord hp hc5 κ.T.card κ.T x l)
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold SCGen.opaths
  rw [intW_sq_le_sum_filter]
  congr 1
  refine List.map_congr_left fun Γ _ => ?_
  split_ifs with h
  · have e : (d : ℝ) ^ l * intW G d (bDisc κ.b κ.τ) Γ = intW_sq_le_J G d (bDisc κ.b κ.τ) Γ := by
      rw [intW_sq_le_intW_eq, h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hdpos.ne', one_pow,
        one_mul]
    rw [e]
  · rfl

/-- The node under its plan name (convention §11.2; signature of `PlanSigs2.lean:23`). -/
theorem rdn_intwpow {d : ℕ} (hd : 2 ≤ d) : RdIntWPowStmt d := rdn_intwpow_proof hd

end NP
end SCClkRows
end CritFPTAS
