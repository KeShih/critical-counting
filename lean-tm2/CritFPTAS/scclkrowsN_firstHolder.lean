import CritFPTAS.SCClkRowsDefsStmt

/-!
# CLOCKS-ROWS node `firstHolder` (obligation `scclkrows`, round 1)

Node file (report `SCCLKROWS-design.md` §11). Frozen statement: `SCClkRowsNodes.lean` v1, line 285
(`N.firstHolder`; plan copy `frozen/scclkrows/plan/PlanSigs.lean`; no `may_assume`); proved here as
`NP.firstHolder_proof` (type verbatim), with `NP.firstHolder_asStmt : FirstHolderStmt d`.

Source: exterior.tex (firstholder): "The total weight of first hits of a set `D` from `x`,
including the factor `Ŵ`, is at most `C min(1, (Σ_{y∈D} Gr(x,y))^{1/ρ_-})`"; clocks.md §6.1.

**Proof.** Write the weight of a descent path `Γ` from `(T, x)` as `μ(Γ) W(Γ)` with the nominal
mass `μ = d^{-|Γ|}` and `W = e^{a|Γ|} ∏ d√(p p')`, `a = h min(τ,1)`. Let `S` be the first-hit
paths into `D`, `B = 2 + 2s > 2` the exponent of `SCAng.c5_inflated_full` at `p̄ = λ_c/(1+λ_c)`.
1. *Hölder at first entrance* (`fh_finset_holder`, from Mathlib's
   `Real.inner_le_weight_mul_Lp_of_nonneg`): `Σ_S μW ≤ (Σ_S μ)^{1-1/B} (Σ_S μ W^B)^{1/B}`.
2. *Stopped moment* (`fhS_le_one`, `fhS_root_le`): along the ordered-deletion recursion `opathsN`,
   the first-hit sum of any nonnegative edge factor `ψ` whose row sums are `≤ 1` below the root and
   `≤ K` at the root is `≤ K` (optional stopping, by induction on the fuel). For `ψ = d^{-1}(e^a w)^B`
   the row bound below the root is the inflated (C5) row inequality `c5_inflated_full` (the node
   occupancy is `parentOcc` of its padded children, `fh_parentOcc_eq`, from `SCGen.op_rec`;
   below the root at most `d` slots); the root (`≤ d+1` slots) costs `K_b = (d+1)(e^h d)^B`.
   For `ψ = d^{-1}` it gives `Σ_S μ ≤ 2`.
3. *Bare first hit along simple paths* (`fh_mass_le_green`): `Γ ↦ x :: Γ.map snd` maps the descent
   paths to `z` injectively (`fh_vl_nodup`) into the simple paths of `restr G T` from `x` to `z`
   (`fh_vl_mem`) with the same length, so `Σ_S μ ≤ Σ_{z∈D} G^{G[T]}(x,z)`
   (`Walks.greenFn_eq_pl`).
Hence `firstHitW ≤ K_b^{1/B} min(2, Σ_D G)^{β} ≤ 2K_b^{1/B} min(1,(Σ_D G)^β)`, `β = 1 - 1/B ∈ (1/2,1)`.

**Reused (exact names):** `SCAng.c5_inflated_full` (C5T, root; the inflated (C5) row inequality
used as the one-step supermartingale bound of `Ŵ^{ρ₊}`), `SCAng.rowMean`, `SCAng.infW`,
`SCAng.angW`, `SCAng.scH`, `parentOcc`, `lamc_pos`; ORDERED-PATH (`SCGenOrdPath`, sngen v1):
`SCGen.opathsN`, `SCGen.kids`, `SCGen.mem_kids`, `SCGen.kids_root_mem`, `SCGen.length_kids`,
`SCGen.op_rec`, `SCGen.sdiff_ord_eq_delN`, `SCGen.occf_self`, `SCGen.occf_of_notMem`,
`SCGen.Zf_delete`, `SCGen.one_le_Zf`, `SCGen.vacf_bounds`, `SCGen.prod_fin_pad`,
`SCGen.sum_map_flatMap`; F:WALKS: `Walks.greenFn_eq_pl`, `Walks.mem_pl`, `Walks.wd`,
`Walks.wd_nonneg`; Mathlib: `Real.inner_le_weight_mul_Lp_of_nonneg`, `Fin.sum_univ_fun_getElem`,
`List.sum_toFinset`, `List.nodup_flatMap`, `Finset.sum_map_toList`. The degree count follows the
proof of `SCGen.opState_len_le`; the padding sum `fh_sum_fin_pad` follows `SCGen.prod_fin_pad`.
(Not usable: `SCAng.psh` and `psh_hc` work on `Fin d`/`α`-words with prefix-free `Finset`s; the
descent sums here are `List` sums over `opathsN`, and the root has `d+1` slots, so the optional
stopping is redone directly on the `opathsN` recursion.)

No hypotheses beyond the frozen statement; no `sorry`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

/-! ## Generic first-hit sums along the ordered-deletion recursion -/

section fh_generic

variable {V : Type*} [DecidableEq V]

/-- Product of an edge factor `ψ (parent occupancy) (child node)` along a descent path, the
parent occupancy of each later edge being `o` of the previous node. -/
def fhPP (o : Finset V × V → ℝ) (ψ : ℝ → Finset V × V → ℝ) : ℝ → List (Finset V × V) → ℝ
  | _, [] => 1
  | p0, q :: Γ => ψ p0 q * fhPP o ψ (o q) Γ

omit [DecidableEq V] in
@[simp] lemma fhPP_nil (o : Finset V × V → ℝ) (ψ : ℝ → Finset V × V → ℝ) (p0 : ℝ) :
    fhPP o ψ p0 [] = 1 := rfl

omit [DecidableEq V] in
@[simp] lemma fhPP_cons (o : Finset V × V → ℝ) (ψ : ℝ → Finset V × V → ℝ) (p0 : ℝ)
    (q : Finset V × V) (Γ : List (Finset V × V)) :
    fhPP o ψ p0 (q :: Γ) = ψ p0 q * fhPP o ψ (o q) Γ := rfl

omit [DecidableEq V] in
lemma fhPP_nonneg {o : Finset V × V → ℝ} {ψ : ℝ → Finset V × V → ℝ} (hψ : ∀ p0 q, 0 ≤ ψ p0 q) :
    ∀ (Γ : List (Finset V × V)) (p0 : ℝ), 0 ≤ fhPP o ψ p0 Γ
  | [], _ => zero_le_one
  | q :: Γ, p0 => mul_nonneg (hψ p0 q) (fhPP_nonneg hψ Γ (o q))

/-- The first-hit sum into `D` from the node `(R, v)` with fuel `n`, for the edge factor `ψ`
(same filter as `firstHitW`). -/
def fhS (ord : Finset V → V → List V) (D : Finset V) (o : Finset V × V → ℝ)
    (ψ : ℝ → Finset V × V → ℝ) (n : ℕ) (R : Finset V) (v : V) : ℝ :=
  ∑ z ∈ D, (((SCGen.opathsN ord n R v z).filter
      (fun Γ => (v ∉ D ∨ Γ = []) ∧ ∀ q ∈ Γ.dropLast, q.2 ∉ D)).map (fhPP o ψ (o (R, v)))).sum

lemma fh_opathsN_succ (ord : Finset V → V → List V) (n : ℕ) (R : Finset V) (v z : V) :
    SCGen.opathsN ord (n + 1) R v z = if v = z then [[]] else
      (SCGen.kids (R.erase v) (ord R v)).flatMap
        (fun p => (SCGen.opathsN ord n p.1 p.2 z).map (fun γ => p :: γ)) := by
  rw [SCGen.opathsN]

lemma fh_ne_nil (ord : Finset V → V → List V) : ∀ (n : ℕ) (R : Finset V) (v z : V), v ≠ z →
    ∀ Γ ∈ SCGen.opathsN ord n R v z, Γ ≠ []
  | 0, R, v, z, _, Γ, h => by simp [SCGen.opathsN] at h
  | n + 1, R, v, z, hvz, Γ, h => by
      rw [fh_opathsN_succ, if_neg hvz] at h
      simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨p, -, γ, -, rfl⟩ := h
      exact List.cons_ne_nil _ _

lemma fh_opathsN_self (ord : Finset V → V → List V) (n : ℕ) (R : Finset V) (v : V) :
    SCGen.opathsN ord n R v v = if n = 0 then [] else [[]] := by
  cases n with
  | zero => simp [SCGen.opathsN]
  | succ n => rw [fh_opathsN_succ, if_pos rfl, if_neg (Nat.succ_ne_zero n)]

omit [DecidableEq V] in
lemma fh_sum_list_swap {α ι : Type*} (D : Finset ι) (K : List α) (X : ι → α → ℝ) :
    ∑ z ∈ D, (K.map (X z)).sum = (K.map (fun p => ∑ z ∈ D, X z p)).sum := by
  induction K with
  | nil => simp
  | cons p K ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- A list whose elements are all `[]`, of length `≤ 1`, has filtered-mapped sum at most `w []`. -/
lemma fh_nil_list_le (L : List (List (Finset V × V))) (hL : L = [] ∨ L = [[]])
    (F : List (Finset V × V) → Bool) (w : List (Finset V × V) → ℝ) (hw : 0 ≤ w []) :
    ((L.filter F).map w).sum ≤ w [] := by
  rcases hL with rfl | rfl
  · simpa using hw
  · simp only [List.filter_cons, List.filter_nil]
    split <;> simp [hw]

/-- **One step of the stopped sum** at a node outside `D`. -/
lemma fhS_succ_le (ord : Finset V → V → List V) (D : Finset V) (o : Finset V × V → ℝ)
    (ψ : ℝ → Finset V × V → ℝ) (hψ : ∀ p0 q, 0 ≤ ψ p0 q) (n : ℕ) (R : Finset V) (v : V)
    (hv : v ∉ D) :
    fhS ord D o ψ (n + 1) R v ≤ ((SCGen.kids (R.erase v) (ord R v)).map (fun p =>
      ψ (o (R, v)) p * (if p.2 ∈ D then 1 else fhS ord D o ψ n p.1 p.2))).sum := by
  set K := SCGen.kids (R.erase v) (ord R v) with hK
  set p0 := o (R, v) with hp0
  -- per-target expansion along the first step
  have hexp : ∀ z ∈ D, (((SCGen.opathsN ord (n + 1) R v z).filter
      (fun Γ => (v ∉ D ∨ Γ = []) ∧ ∀ q ∈ Γ.dropLast, q.2 ∉ D)).map (fhPP o ψ p0)).sum =
      (K.map (fun p => (((SCGen.opathsN ord n p.1 p.2 z).filter
        (fun γ => (v ∉ D ∨ p :: γ = []) ∧ ∀ q ∈ (p :: γ).dropLast, q.2 ∉ D)).map
          (fun γ => ψ p0 p * fhPP o ψ (o p) γ)).sum)).sum := by
    intro z hz
    have hvz : v ≠ z := fun h => hv (h ▸ hz)
    rw [fh_opathsN_succ, if_neg hvz, List.filter_flatMap, SCGen.sum_map_flatMap]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [List.filter_map, List.map_map]
    rfl
  have h1 : fhS ord D o ψ (n + 1) R v = ∑ z ∈ D, (K.map (fun p =>
      (((SCGen.opathsN ord n p.1 p.2 z).filter
        (fun γ => (v ∉ D ∨ p :: γ = []) ∧ ∀ q ∈ (p :: γ).dropLast, q.2 ∉ D)).map
          (fun γ => ψ p0 p * fhPP o ψ (o p) γ)).sum)).sum :=
    Finset.sum_congr rfl hexp
  rw [h1, fh_sum_list_swap]
  refine List.sum_le_sum fun p _ => ?_
  by_cases hpD : p.2 ∈ D
  · rw [if_pos hpD, mul_one]
    calc ∑ z ∈ D, (((SCGen.opathsN ord n p.1 p.2 z).filter
          (fun γ => (v ∉ D ∨ p :: γ = []) ∧ ∀ q ∈ (p :: γ).dropLast, q.2 ∉ D)).map
            (fun γ => ψ p0 p * fhPP o ψ (o p) γ)).sum
        ≤ ∑ z ∈ D, (if p.2 = z then ψ p0 p else 0) := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hz : p.2 = z
          · rw [if_pos hz]
            subst hz
            refine le_trans (fh_nil_list_le _ ?_ _ _ ?_) (le_of_eq (by simp))
            · rw [fh_opathsN_self]; split <;> simp
            · simpa using hψ p0 p
          · rw [if_neg hz]
            have hnil : (SCGen.opathsN ord n p.1 p.2 z).filter
                (fun γ => (v ∉ D ∨ p :: γ = []) ∧ ∀ q ∈ (p :: γ).dropLast, q.2 ∉ D) = [] := by
              rw [List.filter_eq_nil_iff]
              intro γ hγ
              have hne := fh_ne_nil ord n p.1 p.2 z hz γ hγ
              simp [List.dropLast_cons_of_ne_nil hne, hpD]
            rw [hnil]; simp
      _ = ψ p0 p := by rw [Finset.sum_ite_eq]; simp [hpD]
  · rw [if_neg hpD]
    have hfil : ∀ z ∈ D, (SCGen.opathsN ord n p.1 p.2 z).filter
        (fun γ => (v ∉ D ∨ p :: γ = []) ∧ ∀ q ∈ (p :: γ).dropLast, q.2 ∉ D) =
        (SCGen.opathsN ord n p.1 p.2 z).filter
          (fun γ => (p.2 ∉ D ∨ γ = []) ∧ ∀ q ∈ γ.dropLast, q.2 ∉ D) := by
      intro z hz
      have hpz : p.2 ≠ z := fun h => hpD (h ▸ hz)
      refine List.filter_congr fun γ hγ => ?_
      have hne := fh_ne_nil ord n p.1 p.2 z hpz γ hγ
      simp only [List.dropLast_cons_of_ne_nil hne, List.mem_cons, forall_eq_or_imp, hv, hpD,
        not_false_eq_true, true_or, true_and]
    rw [Finset.sum_congr rfl fun z hz => by rw [hfil z hz], fhS, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun z _ => ?_)
    rw [List.sum_map_mul_left]

/-- **Optional stopping below the root.** If the kids of every node are `Good` and the `ψ`-row
sums at `Good` nodes are `≤ 1`, the first-hit sum from a `Good` node outside `D` is `≤ 1`. -/
lemma fhS_le_one (ord : Finset V → V → List V) (D : Finset V) (o : Finset V × V → ℝ)
    (ψ : ℝ → Finset V × V → ℝ) (hψ : ∀ p0 q, 0 ≤ ψ p0 q) (Good : Finset V × V → Prop)
    (hkid : ∀ N : Finset V × V, ∀ p ∈ SCGen.kids (N.1.erase N.2) (ord N.1 N.2), Good p)
    (hrow : ∀ N : Finset V × V, Good N →
      ((SCGen.kids (N.1.erase N.2) (ord N.1 N.2)).map (ψ (o N))).sum ≤ 1) :
    ∀ (n : ℕ) (N : Finset V × V), Good N → N.2 ∉ D → fhS ord D o ψ n N.1 N.2 ≤ 1
  | 0, N, _, _ => by simp [fhS, SCGen.opathsN]
  | n + 1, N, hN, hND => by
      refine (fhS_succ_le ord D o ψ hψ n N.1 N.2 hND).trans ?_
      refine le_trans (List.sum_le_sum fun p hp => ?_) (hrow N hN)
      have hc : (if p.2 ∈ D then 1 else fhS ord D o ψ n p.1 p.2) ≤ 1 := by
        split_ifs with h
        · exact le_rfl
        · exact fhS_le_one ord D o ψ hψ Good hkid hrow n p (hkid N p hp) h
      calc ψ (o (N.1, N.2)) p * (if p.2 ∈ D then 1 else fhS ord D o ψ n p.1 p.2)
          ≤ ψ (o (N.1, N.2)) p * 1 := mul_le_mul_of_nonneg_left hc (hψ _ _)
        _ = ψ (o N) p := mul_one _

/-- The first-hit sum from a node inside `D` is `≤ 1` (only the trivial path counts). -/
lemma fhS_le_one_of_mem (ord : Finset V → V → List V) (D : Finset V) (o : Finset V × V → ℝ)
    (ψ : ℝ → Finset V × V → ℝ) (n : ℕ) (R : Finset V) (v : V) (hv : v ∈ D) :
    fhS ord D o ψ n R v ≤ 1 := by
  unfold fhS
  calc ∑ z ∈ D, (((SCGen.opathsN ord n R v z).filter
        (fun Γ => (v ∉ D ∨ Γ = []) ∧ ∀ q ∈ Γ.dropLast, q.2 ∉ D)).map (fhPP o ψ (o (R, v)))).sum
      ≤ ∑ z ∈ D, (if v = z then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hz : v = z
        · rw [if_pos hz]
          subst hz
          refine le_trans (fh_nil_list_le _ ?_ _ _ ?_) (le_of_eq (by simp))
          · rw [fh_opathsN_self]; split <;> simp
          · simp
        · rw [if_neg hz]
          have hnil : (SCGen.opathsN ord n R v z).filter
              (fun Γ => (v ∉ D ∨ Γ = []) ∧ ∀ q ∈ Γ.dropLast, q.2 ∉ D) = [] := by
            rw [List.filter_eq_nil_iff]
            intro Γ hΓ
            have hne := fh_ne_nil ord n R v z hz Γ hΓ
            simp [hv, hne]
          rw [hnil]; simp
    _ = 1 := by rw [Finset.sum_ite_eq]; simp [hv]

/-- **Optional stopping at the root**: root row sum `≤ K` (`K ≥ 1`) gives a first-hit sum `≤ K`. -/
lemma fhS_root_le (ord : Finset V → V → List V) (D : Finset V) (o : Finset V × V → ℝ)
    (ψ : ℝ → Finset V × V → ℝ) (hψ : ∀ p0 q, 0 ≤ ψ p0 q) (Good : Finset V × V → Prop)
    (hkid : ∀ N : Finset V × V, ∀ p ∈ SCGen.kids (N.1.erase N.2) (ord N.1 N.2), Good p)
    (hrow : ∀ N : Finset V × V, Good N →
      ((SCGen.kids (N.1.erase N.2) (ord N.1 N.2)).map (ψ (o N))).sum ≤ 1)
    (n : ℕ) (R : Finset V) (v : V) {K : ℝ} (hK : 1 ≤ K)
    (hroot : ((SCGen.kids (R.erase v) (ord R v)).map (ψ (o (R, v)))).sum ≤ K) :
    fhS ord D o ψ n R v ≤ K := by
  by_cases hv : v ∈ D
  · exact (fhS_le_one_of_mem ord D o ψ n R v hv).trans hK
  cases n with
  | zero => simp [fhS, SCGen.opathsN]; linarith
  | succ n =>
    refine (fhS_succ_le ord D o ψ hψ n R v hv).trans ?_
    refine le_trans (List.sum_le_sum fun p hp => ?_) hroot
    have hc : (if p.2 ∈ D then 1 else fhS ord D o ψ n p.1 p.2) ≤ 1 := by
      split_ifs with h
      · exact le_rfl
      · exact fhS_le_one ord D o ψ hψ Good hkid hrow n p (hkid (R, v) p hp) h
    calc ψ (o (R, v)) p * (if p.2 ∈ D then 1 else fhS ord D o ψ n p.1 p.2)
        ≤ ψ (o (R, v)) p * 1 := mul_le_mul_of_nonneg_left hc (hψ _ _)
      _ = ψ (o (R, v)) p := mul_one _

/-- Hölder for list sums (Mathlib's `Real.inner_le_weight_mul_Lp_of_nonneg` on `Fin L.length`). -/
lemma fh_list_holder {β : Type*} (L : List β) (μ W : β → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hW : ∀ x, 0 ≤ W x) {B : ℝ} (hB : 1 ≤ B) :
    (L.map (fun x => μ x * W x)).sum ≤
      (L.map μ).sum ^ (1 - B⁻¹) * (L.map (fun x => μ x * W x ^ B)).sum ^ B⁻¹ := by
  rw [← Fin.sum_univ_fun_getElem L (fun x => μ x * W x), ← Fin.sum_univ_fun_getElem L μ,
    ← Fin.sum_univ_fun_getElem L (fun x => μ x * W x ^ B)]
  exact Real.inner_le_weight_mul_Lp_of_nonneg univ hB (fun i : Fin L.length => μ L[i])
    (fun i : Fin L.length => W L[i]) (fun _ => hμ _) (fun _ => hW _)

/-- Hölder for a finite family of list sums (flattened). -/
lemma fh_finset_holder {ι β : Type*} (D : Finset ι) (L : ι → List β) (μ W : β → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hW : ∀ x, 0 ≤ W x) {B : ℝ} (hB : 1 ≤ B) :
    ∑ z ∈ D, ((L z).map (fun x => μ x * W x)).sum ≤
      (∑ z ∈ D, ((L z).map μ).sum) ^ (1 - B⁻¹) *
        (∑ z ∈ D, ((L z).map (fun x => μ x * W x ^ B)).sum) ^ B⁻¹ := by
  have hflat : ∀ f : β → ℝ, ∑ z ∈ D, ((L z).map f).sum = ((D.toList.flatMap L).map f).sum := by
    intro f
    rw [SCGen.sum_map_flatMap, Finset.sum_map_toList]
  rw [hflat, hflat, hflat]
  exact fh_list_holder _ μ W hμ hW hB

end fh_generic

/-! ## The descent tree: slots, occupancies, the (C5) row bound, simple paths -/

section fh_desc

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
lemma fh_kids_snd (R : Finset V) (l : List V) : (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

/-- Children of any node: alive root, parent deleted, adjacent to the parent, inside the parent's
set. -/
lemma fh_kid {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) (N : Finset V × V)
    {p : Finset V × V} (hp : p ∈ SCGen.kids (N.1.erase N.2) (ord N.1 N.2)) :
    p.2 ∈ p.1 ∧ N.2 ∉ p.1 ∧ G.Adj N.2 p.2 ∧ p.1 ⊆ N.1 := by
  obtain ⟨hsub, hpr⟩ := SCGen.mem_kids hp
  have h := ((hord N.1 N.2).2 p.2).1 hpr
  refine ⟨SCGen.kids_root_mem (fun y hy => ?_) (hord N.1 N.2).1 hp, fun h' => ?_, h.2.2,
    hsub.trans (erase_subset _ _)⟩
  · have := ((hord N.1 N.2).2 y).1 hy
    exact mem_erase.2 ⟨this.2.1, this.1⟩
  · exact (mem_erase.1 (hsub h')).1 rfl

/-- Below the root (a deleted neighbour `u`) at most `d` slots (as in `SCGen.opState_len_le`). -/
lemma fh_ord_len_le [Fintype V] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (R : Finset V) (v u : V) (hu : u ∉ R)
    (huv : G.Adj u v) : (ord R v).length ≤ d := by
  rw [← List.toFinset_card_of_nodup (hord R v).1]
  have hs : (ord R v).toFinset ⊆ (G.neighborFinset v).erase u := by
    intro y hy
    rw [List.mem_toFinset, (hord R v).2 y] at hy
    exact mem_erase.2 ⟨fun h => hu (h ▸ hy.1), (G.mem_neighborFinset _ _).2 hy.2.2⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 huv.symm),
    G.card_neighborFinset_eq_degree] at hc
  have := hdeg v
  omega

/-- At the root at most `d + 1` slots. -/
lemma fh_ord_len_le_root [Fintype V] {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (R : Finset V)
    (v : V) : (ord R v).length ≤ d + 1 := by
  rw [← List.toFinset_card_of_nodup (hord R v).1]
  have hs : (ord R v).toFinset ⊆ G.neighborFinset v := by
    intro y hy
    rw [List.mem_toFinset, (hord R v).2 y] at hy
    exact (G.mem_neighborFinset _ _).2 hy.2.2
  have hc := card_le_card hs
  rw [G.card_neighborFinset_eq_degree] at hc
  exact hc.trans (hdeg v)

lemma fh_occ_add_vac {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {R : Finset V} {v : V} (hv : v ∈ R) :
    SCGen.occf G b R v + SCGen.vacf G b R v = 1 := by
  have hZ : SCGen.Zf G b R ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb R)).ne'
  rw [SCGen.occf_self b hv, SCGen.vacf, ← add_div, div_eq_one_iff_eq hZ,
    SCGen.Zf_delete (G := G) b hv]
  ring

lemma fh_occ_bounds {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) {lam : ℝ} (hbl : ∀ v, b v ≤ lam)
    (R : Finset V) (v : V) :
    0 ≤ SCGen.occf G b R v ∧ SCGen.occf G b R v ≤ lam / (1 + lam) := by
  have hlam : 0 ≤ lam := (hb0 v).trans (hbl v)
  by_cases hv : v ∈ R
  · have h := fh_occ_add_vac G hb0 hv
    obtain ⟨h1, h2⟩ := SCGen.vacf_bounds (G := G) hb0 hbl R v
    have hl1 : (1 + lam) ≠ 0 := by linarith
    have e : lam / (1 + lam) = 1 - 1 / (1 + lam) := by field_simp; ring
    constructor <;> linarith
  · rw [SCGen.occf_of_notMem b hv]
    exact ⟨le_rfl, by positivity⟩

omit [DecidableEq V] in
/-- Padding a short list by zeros (pattern `SCGen.prod_fin_pad`). -/
lemma fh_sum_fin_pad {α : Type*} (g : α → ℝ) (L : List α) {k : ℕ} (hk : L.length ≤ k) :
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

omit [DecidableEq V] in
lemma fh_prod_inv {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map (fun q => (f q)⁻¹)).prod = ((L.map f).prod)⁻¹ := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, mul_inv]

/-- **The node occupancy is the parent occupancy of its padded children** (hard-core recursion,
from `SCGen.op_rec`): with at most `d` slots, `p_v = parentOcc(b_v, (p_{u_k})_k padded by 0)`. -/
lemma fh_parentOcc_eq {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) {lam : ℝ} (hbl : ∀ v, b v ≤ lam) {d : ℕ} {R : Finset V}
    {v : V} (hv : v ∈ R) (hlen : (ord R v).length ≤ d) :
    parentOcc (b v) (fun i : Fin d => (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
      (fun q => SCGen.occf G b q.1 q.2)).getD 0) = SCGen.occf G b R v := by
  have hlam : 0 ≤ lam := (hb0 v).trans (hbl v)
  have hZ : ∀ R' ⊆ R, SCGen.Zf G b R' ≠ 0 := fun R' _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 R')).ne'
  have hPpos : 0 < ((SCGen.kids (R.erase v) (ord R v)).map
      (fun q => SCGen.vacf G b q.1 q.2)).prod := by
    refine List.prod_pos fun a ha => ?_
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 ha
    have : (0 : ℝ) < 1 / (1 + lam) := by
      have : (0 : ℝ) < 1 + lam := by linarith
      positivity
    exact lt_of_lt_of_le this (SCGen.vacf_bounds hb0 hbl q.1 q.2).1
  have hprod : ∏ i : Fin d, (1 - (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
      (fun q => SCGen.occf G b q.1 q.2)).getD 0)⁻¹ =
      (((SCGen.kids (R.erase v) (ord R v)).map (fun q => SCGen.vacf G b q.1 q.2)).prod)⁻¹ := by
    rw [← fh_prod_inv, ← SCGen.prod_fin_pad _ (SCGen.kids (R.erase v) (ord R v)) (k := d)
      (by rw [SCGen.length_kids]; exact hlen)]
    refine Fintype.prod_congr _ _ fun i => ?_
    cases h : (SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]? with
    | none => simp
    | some q =>
      have hq : q ∈ SCGen.kids (R.erase v) (ord R v) := List.mem_of_getElem? h
      have hq2 := (fh_kid G hord (R, v) hq).1
      have := fh_occ_add_vac G hb0 hq2
      simp only [Option.map_some, Option.getD_some]
      rw [show 1 - SCGen.occf G b q.1 q.2 = SCGen.vacf G b q.1 q.2 by linarith]
  have hrec := SCGen.op_rec b hv (ord R v) (SCGen.sdiff_ord_eq_delN hord R v) hZ
  have hocc := fh_occ_add_vac G hb0 hv
  have hvac : SCGen.vacf G b R v = 1 / (1 + b v * ((SCGen.kids (R.erase v) (ord R v)).map
      (fun q => SCGen.vacf G b q.1 q.2)).prod) := by
    rw [← hrec, one_div_one_div]
  unfold parentOcc
  rw [hprod, show SCGen.occf G b R v = 1 - SCGen.vacf G b R v by linarith, hvac]
  have hb := hb0 v
  generalize ((SCGen.kids (R.erase v) (ord R v)).map (fun q => SCGen.vacf G b q.1 q.2)).prod = P
    at hPpos ⊢
  have h1 : 0 < 1 + b v * P := by nlinarith
  have h2 : 0 < P⁻¹ + b v := by have := inv_pos.2 hPpos; linarith
  field_simp
  ring

/-- **The inflated (C5) row bound below the root** (`SCAng.c5_inflated_full` applied to the
padded children): `Σ_k d⁻¹ (e^{h min(τ,1)} d √(p_v p_k))^B ≤ 1`. -/
lemma fh_row_le [Fintype V] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {τ : ℝ} (hτ : 0 ≤ τ) {B : ℝ} (hB : 0 < B)
    (hrow : ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) →
      (∀ i, p i ≤ lamc d / (1 + lamc d)) → SCAng.rowMean B (SCAng.infW d lam t p) ≤ 1)
    (R : Finset V) (v u : V) (hv : v ∈ R) (hu : u ∉ R) (huv : G.Adj u v) :
    ((SCGen.kids (R.erase v) (ord R v)).map (fun q => (d : ℝ)⁻¹ *
      (Real.exp (SCAng.scH d * min τ 1) * ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v *
        SCGen.occf G (bDisc b τ) q.1 q.2))) ^ B)).sum ≤ 1 := by
  have hb'0 : ∀ v, 0 ≤ bDisc b τ v := fun v => mul_nonneg (hb v).1 (Real.exp_pos _).le
  have hb'1 : ∀ v, bDisc b τ v ≤ lamc d := fun v => by
    have : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc bDisc b τ v = b v * Real.exp (-τ) := rfl
      _ ≤ b v * 1 := mul_le_mul_of_nonneg_left this (hb v).1
      _ = b v := mul_one _
      _ ≤ lamc d := (hb v).2
  have hlen : (ord R v).length ≤ d := fh_ord_len_le G hord hdeg R v u hu huv
  have hKlen : (SCGen.kids (R.erase v) (ord R v)).length ≤ d := by
    rw [SCGen.length_kids]; exact hlen
  have hpar := fh_parentOcc_eq G hord hb'0 hb'1 hv hlen
  set p : Fin d → ℝ := fun i => (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
      (fun q => SCGen.occf G (bDisc b τ) q.1 q.2)).getD 0 with hp
  have hpb : ∀ i, 0 ≤ p i ∧ p i ≤ lamc d / (1 + lamc d) := by
    intro i
    have hl0 := lamc_pos hd
    simp only [hp]
    cases (SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]? with
    | none => exact ⟨le_rfl, by positivity⟩
    | some q => exact fh_occ_bounds G hb'0 hb'1 q.1 q.2
  have key := hrow (b v) τ (hb v).1 (hb v).2 hτ p (fun i => (hpb i).1) (fun i => (hpb i).2)
  unfold SCAng.rowMean at key
  rw [Finset.mul_sum] at key
  rw [← fh_sum_fin_pad _ _ hKlen]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) key
  have hinf : SCAng.infW d (b v) τ p i = Real.exp (SCAng.scH d * τ) *
      ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v * p i)) := by
    unfold SCAng.infW SCAng.angW
    rw [← hpar]
    rfl
  have hexp : Real.exp (SCAng.scH d * min τ 1) ≤ Real.exp (SCAng.scH d * τ) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_left _ _) (SCAng.scH_pos hd).le)
  cases h : (SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]? with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (SCAng.infW_nonneg _ _ _ _ _) _)
  | some q =>
    simp only [Option.map_some, Option.getD_some]
    have hpi : p i = SCGen.occf G (bDisc b τ) q.1 q.2 := by simp [hp, h]
    rw [hinf, hpi]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Real.rpow_le_rpow (by positivity) ?_ hB.le
    exact mul_le_mul_of_nonneg_right hexp (by positivity)

/-- **The root row** (`≤ d+1` slots): `Σ_k d⁻¹ (e^{h min(τ,1)} d √(p_x p_k))^B ≤ (d+1)(e^h d)^B`. -/
lemma fh_root_le [Fintype V] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {τ : ℝ} (hτ : 0 ≤ τ) {B : ℝ} (hB : 0 < B)
    (R : Finset V) (v : V) :
    ((SCGen.kids (R.erase v) (ord R v)).map (fun q => (d : ℝ)⁻¹ *
      (Real.exp (SCAng.scH d * min τ 1) * ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v *
        SCGen.occf G (bDisc b τ) q.1 q.2))) ^ B)).sum ≤
      ((d : ℝ) + 1) * (Real.exp (SCAng.scH d) * d) ^ B := by
  have hb'0 : ∀ v, 0 ≤ bDisc b τ v := fun v => mul_nonneg (hb v).1 (Real.exp_pos _).le
  have hb'1 : ∀ v, bDisc b τ v ≤ lamc d := fun v => by
    have : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc bDisc b τ v = b v * Real.exp (-τ) := rfl
      _ ≤ b v * 1 := mul_le_mul_of_nonneg_left this (hb v).1
      _ = b v := mul_one _
      _ ≤ lamc d := (hb v).2
  have hl0 := lamc_pos hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hocc1 : ∀ R' v', SCGen.occf G (bDisc b τ) R' v' ≤ 1 := fun R' v' => by
    have := (fh_occ_bounds G hb'0 hb'1 R' v').2
    have : lamc d / (1 + lamc d) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hocc0 : ∀ R' v', 0 ≤ SCGen.occf G (bDisc b τ) R' v' := fun R' v' =>
    (fh_occ_bounds G hb'0 hb'1 R' v').1
  have hc0 : 0 ≤ (Real.exp (SCAng.scH d) * d) ^ B := Real.rpow_nonneg (by positivity) _
  have hterm : ∀ q ∈ (SCGen.kids (R.erase v) (ord R v)).map (fun q => (d : ℝ)⁻¹ *
      (Real.exp (SCAng.scH d * min τ 1) * ((d : ℝ) * Real.sqrt (SCGen.occf G (bDisc b τ) R v *
        SCGen.occf G (bDisc b τ) q.1 q.2))) ^ B), q ≤ (Real.exp (SCAng.scH d) * d) ^ B := by
    intro y hy
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hy
    have hinv : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hsq : Real.sqrt (SCGen.occf G (bDisc b τ) R v * SCGen.occf G (bDisc b τ) q.1 q.2) ≤ 1 :=
      Real.sqrt_le_one.2 (mul_le_one₀ (hocc1 _ _) (hocc0 _ _) (hocc1 _ _))
    have hexp : Real.exp (SCAng.scH d * min τ 1) ≤ Real.exp (SCAng.scH d) := by
      refine Real.exp_le_exp.2 ?_
      have := SCAng.scH_pos hd
      have : min τ 1 ≤ 1 := min_le_right _ _
      nlinarith
    have hbase : Real.exp (SCAng.scH d * min τ 1) * ((d : ℝ) * Real.sqrt
        (SCGen.occf G (bDisc b τ) R v * SCGen.occf G (bDisc b τ) q.1 q.2)) ≤
        Real.exp (SCAng.scH d) * d := by
      refine mul_le_mul hexp ?_ (by positivity) (by positivity)
      calc (d : ℝ) * Real.sqrt _ ≤ d * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = d := mul_one _
    calc (d : ℝ)⁻¹ * _ ^ B ≤ 1 * (Real.exp (SCAng.scH d) * d) ^ B :=
          mul_le_mul hinv (Real.rpow_le_rpow (by positivity) hbase hB.le)
            (Real.rpow_nonneg (by positivity) _) zero_le_one
      _ = _ := one_mul _
  refine (List.sum_le_card_nsmul _ _ hterm).trans ?_
  rw [List.length_map, SCGen.length_kids, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc0
  exact_mod_cast fh_ord_len_le_root G hord hdeg R v

/-- Mass rows: `≤ 1` below the root, `≤ 2` at the root. -/
lemma fh_mass_row_le {d : ℕ} (hd : 2 ≤ d) {ord : Finset V → V → List V} (R : Finset V) (v : V)
    {c : ℝ} (hc : ((ord R v).length : ℝ) ≤ c) :
    ((SCGen.kids (R.erase v) (ord R v)).map (fun _ => (d : ℝ)⁻¹)).sum ≤ c * (d : ℝ)⁻¹ := by
  have hle : ∀ y ∈ (SCGen.kids (R.erase v) (ord R v)).map (fun _ => (d : ℝ)⁻¹), y ≤ (d : ℝ)⁻¹ := by
    intro y hy
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hy
    exact le_rfl
  refine (List.sum_le_card_nsmul _ _ hle).trans ?_
  rw [List.length_map, SCGen.length_kids, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma fh_angProd_nonneg {d : ℕ} (b : V → ℝ) :
    ∀ (Γ : List (Finset V × V)) (p0 : ℝ), 0 ≤ angProd G d b p0 Γ
  | [], _ => by rw [angProd]; exact zero_le_one
  | q :: Γ, p0 => by
    rw [angProd]
    exact mul_nonneg (by positivity) (fh_angProd_nonneg b Γ _)

/-- The powered path weight is the path product of the powered edge factors. -/
lemma fh_wt_pow {d : ℕ} (b : V → ℝ) (a B : ℝ) : ∀ (Γ : List (Finset V × V)) (p0 : ℝ),
    ((d : ℝ)⁻¹) ^ Γ.length * (Real.exp (a * Γ.length) * angProd G d b p0 Γ) ^ B =
      fhPP (fun q => SCGen.occf G b q.1 q.2) (fun p0 q => (d : ℝ)⁻¹ *
        (Real.exp a * ((d : ℝ) * Real.sqrt (p0 * SCGen.occf G b q.1 q.2))) ^ B) p0 Γ
  | [], p0 => by simp [angProd]
  | q :: Γ, p0 => by
    rw [fhPP_cons, ← fh_wt_pow b a B Γ, angProd]
    have hA := fh_angProd_nonneg G (d := d) b Γ (SCGen.occf G b q.1 q.2)
    have e : Real.exp (a * ((q :: Γ).length : ℕ)) * ((d : ℝ) * Real.sqrt (p0 *
        SCGen.occf G b q.1 q.2) * angProd G d b (SCGen.occf G b q.1 q.2) Γ) =
        (Real.exp a * ((d : ℝ) * Real.sqrt (p0 * SCGen.occf G b q.1 q.2))) *
          (Real.exp (a * Γ.length) * angProd G d b (SCGen.occf G b q.1 q.2) Γ) := by
      rw [List.length_cons, Nat.cast_succ, mul_add, mul_one, Real.exp_add]
      ring
    rw [e, Real.mul_rpow (by positivity) (mul_nonneg (Real.exp_pos _).le hA), List.length_cons,
      pow_succ']
    ring

omit [DecidableRel G.Adj] in
/-- The nominal mass is the path product of `d⁻¹`. -/
lemma fh_mass_eq {d : ℕ} (o : Finset V × V → ℝ) : ∀ (Γ : List (Finset V × V)) (p0 : ℝ),
    ((d : ℝ)⁻¹) ^ Γ.length = fhPP o (fun _ _ => (d : ℝ)⁻¹) p0 Γ
  | [], _ => by simp
  | q :: Γ, p0 => by rw [fhPP_cons, ← fh_mass_eq o Γ, List.length_cons, pow_succ']

/-- Descent paths are simple paths of `G[T]`: the vertex list `v :: Γ.map snd` ends at `z`, has
no repetition, stays in `R` and follows edges of `restr G T`. -/
lemma fh_vl_mem {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) (T : Finset V)
    (z : V) (n : ℕ) : ∀ (R : Finset V) (v : V), v ∈ R → R ⊆ T →
    ∀ Γ ∈ SCGen.opathsN ord n R v z,
      (v :: Γ.map Prod.snd).getLast? = some z ∧ (v :: Γ.map Prod.snd).Nodup ∧
        (∀ w ∈ v :: Γ.map Prod.snd, w ∈ R) ∧ (v :: Γ.map Prod.snd).IsChain (restr G T).Adj := by
  induction n with
  | zero => intro R v _ _ Γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R v hv hRT Γ h
    rw [fh_opathsN_succ] at h
    split_ifs at h with hvz
    · rw [List.mem_singleton] at h
      subst h; subst hvz
      exact ⟨rfl, List.nodup_singleton _, by simpa using hv, List.isChain_singleton _⟩
    · simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨p, hp, γ, hγ, rfl⟩ := h
      obtain ⟨hp2, hvp, hadj, hsub⟩ := fh_kid G hord (R, v) hp
      obtain ⟨h1, h2, h3, h4⟩ := ih p.1 p.2 hp2 (hsub.trans hRT) γ hγ
      simp only [List.map_cons]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.getLast?_cons_cons]; exact h1
      · exact List.nodup_cons.2 ⟨fun hm => hvp (h3 v hm), h2⟩
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hv
        · exact hsub (h3 w hw)
      · rw [List.isChain_cons_cons]
        exact ⟨⟨hadj, hRT hv, hRT (hsub hp2)⟩, h4⟩

/-- Distinct descent paths have distinct vertex lists. -/
lemma fh_vl_nodup {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) (z : V)
    (n : ℕ) : ∀ (R : Finset V) (v : V),
    ((SCGen.opathsN ord n R v z).map (fun Γ => v :: Γ.map Prod.snd)).Nodup := by
  induction n with
  | zero => intro R v; simp [SCGen.opathsN]
  | succ n ih =>
    intro R v
    rw [fh_opathsN_succ]
    split_ifs with hvz
    · simp
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun p _ => ?_, ?_⟩
      · rw [List.map_map]
        have e : ((fun Γ => v :: Γ.map Prod.snd) ∘ fun γ => p :: γ) =
            (List.cons v) ∘ (fun γ => p.2 :: γ.map Prod.snd) := by
          funext γ; simp
        rw [e, ← List.map_map]
        exact (ih p.1 p.2).map List.cons_injective
      · have hK : (SCGen.kids (R.erase v) (ord R v)).Pairwise (fun p p' => p.2 ≠ p'.2) := by
          have := (hord R v).1
          rw [← fh_kids_snd (R.erase v) (ord R v), List.nodup_iff_pairwise_ne,
            List.pairwise_map] at this
          exact this
        refine hK.imp fun {p p'} hne => ?_
        intro l hl hl'
        simp only [List.map_map] at hl hl'
        obtain ⟨γ, _, rfl⟩ := List.mem_map.1 hl
        obtain ⟨γ', _, h⟩ := List.mem_map.1 hl'
        simp only [Function.comp, List.map_cons, List.cons.injEq, true_and] at h
        exact hne h.1.symm

/-- **Bare first hit along simple paths**: the nominal mass of the descent paths from `(T, x)` to
`z` is at most the Green function of `G[T]`. -/
lemma fh_mass_le_green [Fintype V] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (d : ℕ) (T : Finset V) (x z : V) (hx : x ∈ T) :
    ((SCGen.opaths ord T x z).map (fun Γ => ((d : ℝ)⁻¹) ^ Γ.length)).sum ≤
      Walks.greenFn (restr G T) d x z := by
  have hnd : ((SCGen.opaths ord T x z).map (fun Γ => x :: Γ.map Prod.snd)).Nodup :=
    fh_vl_nodup G hord z (T.card + 1) T x
  have h1 : (SCGen.opaths ord T x z).map (fun Γ => ((d : ℝ)⁻¹) ^ Γ.length) =
      ((SCGen.opaths ord T x z).map (fun Γ => x :: Γ.map Prod.snd)).map (Walks.wd d) := by
    rw [List.map_map]
    refine List.map_congr_left fun Γ _ => ?_
    simp [Walks.wd]
  rw [h1, ← List.sum_toFinset _ hnd, Walks.greenFn_eq_pl]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => Walks.wd_nonneg d l
  intro l hl
  rw [List.mem_toFinset, List.mem_map] at hl
  obtain ⟨Γ, hΓ, rfl⟩ := hl
  obtain ⟨h1, h2, -, h4⟩ := fh_vl_mem G hord T z (T.card + 1) T x hx subset_rfl Γ hΓ
  exact Walks.mem_pl.2 ⟨rfl, h1, h2, h4⟩

end fh_desc

/-! ## Assembly -/

section fh_main

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Core estimate**: `firstHitW ≤ min(2, Σ_D G^{G[T]}(x,·))^{1-1/B} K_b^{1/B}` with the exponent
`B = 2 + 2s` of the (C5) row inequality and `K_b = (d+1)(e^h d)^B`. -/
theorem fh_core {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ} (hB1 : 1 ≤ B)
    (hrow : ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) →
      (∀ i, p i ≤ lamc d / (1 + lamc d)) → SCAng.rowMean B (SCAng.infW d lam t p) ≤ 1)
    (κ : DescCfg V) (x : V) (hκ : κ.Valid G d x) (D : Finset V) :
    firstHitW G d κ.b κ.τ κ.ord κ.T x D ≤
      (min 2 (∑ y ∈ D, Walks.greenFn (restr G κ.T) d x y)) ^ (1 - B⁻¹) *
        (((d : ℝ) + 1) * (Real.exp (SCAng.scH d) * d) ^ B) ^ B⁻¹ := by
  obtain ⟨hxT, hb, hτ, hord⟩ := hκ
  have hB0 : 0 < B := by linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb'0 : ∀ v, 0 ≤ bDisc κ.b κ.τ v := fun v => mul_nonneg (hb v).1 (Real.exp_pos _).le
  -- the objects
  let o : Finset V × V → ℝ := fun q => SCGen.occf G (bDisc κ.b κ.τ) q.1 q.2
  let a : ℝ := SCAng.scH d * min κ.τ 1
  let Lf : V → List (List (Finset V × V)) := fun z => (SCGen.opaths κ.ord κ.T x z).filter
    (fun Γ => (x ∉ D ∨ Γ = []) ∧ ∀ q ∈ Γ.dropLast, q.2 ∉ D)
  let μ : List (Finset V × V) → ℝ := fun Γ => ((d : ℝ)⁻¹) ^ Γ.length
  let W : List (Finset V × V) → ℝ := fun Γ =>
    Real.exp (a * Γ.length) * angProd G d (bDisc κ.b κ.τ) (o (κ.T, x)) Γ
  let ψb : ℝ → Finset V × V → ℝ := fun p0 q => (d : ℝ)⁻¹ *
    (Real.exp a * ((d : ℝ) * Real.sqrt (p0 * o q))) ^ B
  let ψ0 : ℝ → Finset V × V → ℝ := fun _ _ => (d : ℝ)⁻¹
  let Good : Finset V × V → Prop := fun N => N.2 ∈ N.1 ∧ ∃ u, u ∉ N.1 ∧ G.Adj u N.2
  have hμ : ∀ Γ, 0 ≤ μ Γ := fun Γ => by positivity
  have hW : ∀ Γ, 0 ≤ W Γ := fun Γ =>
    mul_nonneg (Real.exp_pos _).le (fh_angProd_nonneg G _ Γ _)
  have hψb : ∀ p0 q, 0 ≤ ψb p0 q := fun p0 q =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have hψ0 : ∀ p0 q, 0 ≤ ψ0 p0 q := fun _ _ => by positivity
  have hkid : ∀ N : Finset V × V, ∀ p ∈ SCGen.kids (N.1.erase N.2) (κ.ord N.1 N.2), Good p :=
    fun N p hp => by
      obtain ⟨hp2, hvp, hadj, -⟩ := fh_kid G hord N hp
      exact ⟨hp2, N.2, hvp, hadj⟩
  -- (1) the weight
  have hA : firstHitW G d κ.b κ.τ κ.ord κ.T x D =
      ∑ z ∈ D, ((Lf z).map (fun Γ => μ Γ * W Γ)).sum := by
    unfold firstHitW
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    refine List.map_congr_left fun Γ _ => ?_
    simp only [μ, W, a, o, mul_assoc]
  -- (2) Hölder at first entrance
  have hH := fh_finset_holder D Lf μ W hμ hW hB1
  -- (3) the stopped `B`-moment
  have hMB : ∑ z ∈ D, ((Lf z).map (fun Γ => μ Γ * W Γ ^ B)).sum ≤
      ((d : ℝ) + 1) * (Real.exp (SCAng.scH d) * d) ^ B := by
    have e : ∑ z ∈ D, ((Lf z).map (fun Γ => μ Γ * W Γ ^ B)).sum =
        fhS κ.ord D o ψb (κ.T.card + 1) κ.T x := by
      unfold fhS
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      have hL : Lf z = (SCGen.opathsN κ.ord (κ.T.card + 1) κ.T x z).filter
          (fun Γ => (x ∉ D ∨ Γ = []) ∧ ∀ q ∈ Γ.dropLast, q.2 ∉ D) := rfl
      have hfun : (fun Γ => μ Γ * W Γ ^ B) = fhPP o ψb (o (κ.T, x)) := funext fun Γ => by
        simp only [μ, W, ψb, o]
        exact fh_wt_pow G (d := d) (bDisc κ.b κ.τ) a B Γ (SCGen.occf G (bDisc κ.b κ.τ) κ.T x)
      rw [hfun, hL]
      congr 1
      all_goals exact List.filter_congr fun Γ _ => by simp only [decide_eq_decide]
    rw [e]
    have hK1 : 1 ≤ ((d : ℝ) + 1) * (Real.exp (SCAng.scH d) * d) ^ B := by
      have h1 : (1 : ℝ) ≤ Real.exp (SCAng.scH d) * d := by
        have := Real.one_le_exp (SCAng.scH_pos hd).le
        nlinarith
      have h2 : (1 : ℝ) ≤ (Real.exp (SCAng.scH d) * d) ^ B := Real.one_le_rpow h1 hB0.le
      nlinarith
    refine fhS_root_le κ.ord D o ψb hψb Good hkid ?_ _ κ.T x hK1 ?_
    · rintro N ⟨hN, u, hu, huv⟩
      exact fh_row_le G hd hdeg hord hb hτ hB0 hrow N.1 N.2 u hN hu huv
    · exact fh_root_le G hd hdeg hord hb hτ hB0 κ.T x
  -- (4) the nominal mass: `≤ 2` and `≤ Σ_D G^{G[T]}`
  have hM2 : ∑ z ∈ D, ((Lf z).map μ).sum ≤ 2 := by
    have e : ∑ z ∈ D, ((Lf z).map μ).sum = fhS κ.ord D o ψ0 (κ.T.card + 1) κ.T x := by
      unfold fhS
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      have hL : Lf z = (SCGen.opathsN κ.ord (κ.T.card + 1) κ.T x z).filter
          (fun Γ => (x ∉ D ∨ Γ = []) ∧ ∀ q ∈ Γ.dropLast, q.2 ∉ D) := rfl
      have hfun : μ = fhPP o ψ0 (o (κ.T, x)) := funext fun Γ => by
        simp only [μ, ψ0]
        exact fh_mass_eq (d := d) o Γ (o (κ.T, x))
      rw [hfun, hL]
      congr 1
      all_goals exact List.filter_congr fun Γ _ => by simp only [decide_eq_decide]
    rw [e]
    refine fhS_root_le κ.ord D o ψ0 hψ0 Good hkid ?_ _ κ.T x (by norm_num) ?_
    · rintro N ⟨hN, u, hu, huv⟩
      refine (fh_mass_row_le hd N.1 N.2 (c := d) ?_).trans ?_
      · exact_mod_cast fh_ord_len_le G hord hdeg N.1 N.2 u hu huv
      · rw [mul_inv_cancel₀ (by positivity)]
    · refine (fh_mass_row_le hd κ.T x (c := d + 1) ?_).trans ?_
      · exact_mod_cast fh_ord_len_le_root G hord hdeg κ.T x
      · rw [add_mul, mul_inv_cancel₀ (by positivity), one_mul]
        have : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith
  have hMG : ∑ z ∈ D, ((Lf z).map μ).sum ≤ ∑ y ∈ D, Walks.greenFn (restr G κ.T) d x y := by
    refine Finset.sum_le_sum fun z _ => ?_
    refine le_trans ?_ (fh_mass_le_green G hord d κ.T x z hxT)
    exact ((List.filter_sublist).map μ).sum_le_sum fun y hy => by
      obtain ⟨Γ, _, rfl⟩ := List.mem_map.1 hy
      exact hμ Γ
  -- (5) combine
  have hM0 : 0 ≤ ∑ z ∈ D, ((Lf z).map μ).sum :=
    Finset.sum_nonneg fun z _ => List.sum_nonneg fun y hy => by
      obtain ⟨Γ, _, rfl⟩ := List.mem_map.1 hy
      exact hμ Γ
  have hMB0 : 0 ≤ ∑ z ∈ D, ((Lf z).map (fun Γ => μ Γ * W Γ ^ B)).sum :=
    Finset.sum_nonneg fun z _ => List.sum_nonneg fun y hy => by
      obtain ⟨Γ, _, rfl⟩ := List.mem_map.1 hy
      exact mul_nonneg (hμ Γ) (Real.rpow_nonneg (hW Γ) _)
  have hβ0 : 0 ≤ 1 - B⁻¹ := by
    have : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1
    linarith
  rw [hA]
  refine hH.trans (mul_le_mul ?_ ?_ (Real.rpow_nonneg hMB0 _) (Real.rpow_nonneg (le_min
    (by norm_num) (Finset.sum_nonneg fun y _ => Walks.greenFn_nonneg _ _ _ _)) _))
  · exact Real.rpow_le_rpow hM0 (le_min hM2 hMG) hβ0
  · exact Real.rpow_le_rpow hMB0 hMB (inv_nonneg.2 hB0.le)

end fh_main

/-! ## The frozen statement -/

/-- **[FIRST-HOLDER]** (exterior.tex (firstholder): "The total weight of first hits of a set `D`
from `x`, including the factor `Ŵ`, is at most `C min(1, (Σ_{y∈D} Gr(x,y))^{1/ρ_-})`"; clocks.md §6.1
"for some `β > 1/2`, the weighted mass of a first-hit event of bare probability `b` is at most
`C b^β`"). `β = 1/ρ_-`; the Green function of the descent graph `G[T]`. -/
theorem firstHolder {d : ℕ} (hd : 2 ≤ d) : ∃ β C : ℝ, 1 / 2 < β ∧ β ≤ 1 ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ D : Finset V,
        firstHitW G d κ.b κ.τ κ.ord κ.T x D ≤
          C * min 1 ((∑ y ∈ D, Walks.greenFn (restr G κ.T) d x y) ^ β) := by
  have hl0 := lamc_pos hd
  have hp0 : (0 : ℝ) ≤ lamc d / (1 + lamc d) := by positivity
  have hp1 : lamc d / (1 + lamc d) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨s, hs, hrow⟩ := SCAng.c5_inflated_full hd hp0 hp1
  have hB2 : 2 < 2 + 2 * s := by linarith
  have hB1 : 1 ≤ 2 + 2 * s := by linarith
  have hB0 : 0 < 2 + 2 * s := by linarith
  set B := 2 + 2 * s with hBdef
  set Kb := ((d : ℝ) + 1) * (Real.exp (SCAng.scH d) * d) ^ B with hKb
  have hKb0 : 0 ≤ Kb := by
    have : (0 : ℝ) ≤ (Real.exp (SCAng.scH d) * d) ^ B := Real.rpow_nonneg (by positivity) _
    positivity
  refine ⟨1 - B⁻¹, 2 * Kb ^ B⁻¹, ?_, ?_, ?_, ?_⟩
  · have : B⁻¹ < 1 / 2 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) hB2
    linarith
  · have : 0 ≤ B⁻¹ := inv_nonneg.2 hB0.le
    linarith
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hKb0 _)
  intro V _ _ G _ hdeg κ x hκ D
  have hβ1 : 1 - B⁻¹ ≤ 1 := by have : 0 ≤ B⁻¹ := inv_nonneg.2 hB0.le; linarith
  have hβ0 : 0 ≤ 1 - B⁻¹ := by
    have : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1
    linarith
  have hcore := fh_core G hd hdeg hB1 hrow κ x hκ D
  set X := ∑ y ∈ D, Walks.greenFn (restr G κ.T) d x y with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun y _ => Walks.greenFn_nonneg _ _ _ _
  have hXβ0 : 0 ≤ X ^ (1 - B⁻¹) := Real.rpow_nonneg hX0 _
  -- `min(2, X)^β ≤ 2 min(1, X^β)`
  have hmin : (min 2 X) ^ (1 - B⁻¹) ≤ 2 * min 1 (X ^ (1 - B⁻¹)) := by
    have hm0 : 0 ≤ min 2 X := le_min (by norm_num) hX0
    have h2 : (min 2 X) ^ (1 - B⁻¹) ≤ 2 := by
      calc (min 2 X) ^ (1 - B⁻¹) ≤ (2 : ℝ) ^ (1 - B⁻¹) :=
            Real.rpow_le_rpow hm0 (min_le_left _ _) hβ0
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
        _ = 2 := Real.rpow_one 2
    have hXb : (min 2 X) ^ (1 - B⁻¹) ≤ X ^ (1 - B⁻¹) :=
      Real.rpow_le_rpow hm0 (min_le_right _ _) hβ0
    rcases le_total (X ^ (1 - B⁻¹)) 1 with h | h
    · rw [min_eq_right h]; linarith
    · rw [min_eq_left h]; linarith
  calc firstHitW G d κ.b κ.τ κ.ord κ.T x D ≤ (min 2 X) ^ (1 - B⁻¹) * Kb ^ B⁻¹ := hcore
    _ ≤ (2 * min 1 (X ^ (1 - B⁻¹))) * Kb ^ B⁻¹ :=
        mul_le_mul_of_nonneg_right hmin (Real.rpow_nonneg hKb0 _)
    _ = 2 * Kb ^ B⁻¹ * min 1 (X ^ (1 - B⁻¹)) := by ring

/-- The name requested by the prover task (same frozen signature). -/
theorem firstHolder_proof {d : ℕ} (hd : 2 ≤ d) : ∃ β C : ℝ, 1 / 2 < β ∧ β ≤ 1 ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ D : Finset V,
        firstHitW G d κ.b κ.τ κ.ord κ.T x D ≤
          C * min 1 ((∑ y ∈ D, Walks.greenFn (restr G κ.T) d x y) ^ β) :=
  firstHolder hd

/-- Bridge check: the node as its `Stmt` proposition (`FirstHolderStmt`, SCClkRowsDefsStmt). -/
theorem firstHolder_asStmt {d : ℕ} (hd : 2 ≤ d) : FirstHolderStmt d :=
  firstHolder hd

end NP
end SCClkRows
end CritFPTAS
