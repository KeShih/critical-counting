import CritFPTAS.SCForestDefsNodes

/-!
# SC-FOREST node [F11-FINAL] `signed_of` (obligation `scforest`; deterministic given the hypotheses)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean` (v2, line 298), theorem
`CritFPTAS.SCForest.signed_of {d : ℕ} (hd : 2 ≤ d) (hCore : CoreStmt d) (hD0 : Depth0Stmt d)
(hSame : SameStmt d) : SignedStmt d`. Proved here as `CritFPTAS.SCForest.N.signed_of` (node-file
convention, report §11.2: the frozen binders and conclusion verbatim, then one hypothesis per
`may_assume` entry, copied from `PlanSigs.lean`), and restated as
`CritFPTAS.SCForest.signed_of_proof` with the same type.

`may_assume` hypothesis (the only one of the plan; a frozen node statement of `SCForestNodes.lean` as
a proposition of `SCForestDefsNodes.lean`; the final assembly discharges it with `ext_full`):
* `H_ext_full : ExtFullStmt d` ([EXT-FULL] `ext_full`; parts (2), (3), (5)).

Source (forest.md §4, last paragraph): "To pass to (F11), remove the depth-zero chords and those
within one exterior tree, using the short-lag and same-owner estimates already proved. Multiply the
remaining sum by `d²` to change depth conventions."

## Proof

Fix a bare-live prefix with path `l`, `vs = V(l)`, `H = G[S] − vs`, `X = N(vs) ∖ vs`, and an
admissible exterior datum `(par, asg)`. Put `parF := extToFull X par asg`, a full breadth-first
forest of `G[S]` from `vs` (EXT-FULL (3)); it agrees with `par` off `X`, so by EXT-FULL (5) the
exterior chords are exactly the full chords with both endpoints off `vs`. On such a chord both
endpoints are rooted in `H`, so their full depths are the exterior depths plus one (EXT-FULL (2)) and

  `edgeSign_H(e) = d² · edgeSign_G(e)`                                  (`signed_of_edgeSign`).

A full chord with an endpoint on `vs` has full depth `0` (`signed_of_depth_mem`), so it is counted by
`depth0Count`, and `|edgeSign_G| ≤ 1` there (`abs_edgeSign_le`). A chord with both endpoints in one
exterior tree (`¬ DiffTree`) is a same-owner chord and `|edgeSign_H(e)| ≤ d^{-2 r_e}`
(`abs_edgeSign_le`). Hence (`signed_of_det`)

  `signedE = d² (S_t − Σ_{full chords meeting vs} edgeSign_G) − Σ_{chords in one tree} edgeSign_H`,
  `|signedE| ≤ d² |S_t| + d² · depth0Count + sameW`.

Charges (`signed_of`): `fullSQ` and `depth0Q` are charged on full data (`hCore`, `hD0`); they are read
at the full datum `extToFull X par asg` of the exterior datum (`signed_of_pull`, through EXT-FULL
(3)) and scaled by `d²` (`signed_of_smul`); `sameQ` is charged on exterior data (`hSame`, the same
`asg`). `charged_add` (which uses `isCharge_add`) and `charged_mono` with `signed_of_det` conclude.
(The plan's bound `d · depth0Count` is sharper by a factor `d`; `d²` suffices since the charge
constants are free.)

## Reuse

`charged_add`, `charged_mono`, `abs_edgeSign_le` (SC-FOREST API, `SCForestCharge`); the definitions
`signedE`, `fullS`, `fullChords`, `depth0Count`, `sameW`, `SameOwner`, `DiffTree`, `edgeSign`,
`extToFull`, `ExtFullStmt`, `signedQ`, `fullSQ`, `depth0Q`, `sameQ`; `signed_of_pull` is the mirror
image (full → exterior data) of `SCForestN_f8_of_f1.f8_of_f1_pull` (exterior → full), and
`signed_of_depth_mem` duplicates `ext_full_depth_of_mem` / `f8_of_f1_depth_of_mem` (node files never
import each other; the final assembly may merge them); Mathlib `Finset.sum_filter_add_sum_filter_not`, `Finset.abs_sum_le_sum_abs`,
`Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.card_le_card`, `Finset.sum_const`,
`Finset.mul_sum`, `Finset.sum_congr`, `Nat.sInf_le`, `Sym2.ind`, `Sym2.mem_iff`, `Sym2.mem_mk_left`,
`Sym2.mem_mk_right`, `Sym2.lift_mk`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

/-! ## Deterministic part -/

section det

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- A vertex of the root set has depth `0`. -/
lemma signed_of_depth_mem (G : SimpleGraph V) (vs : Finset V) {x : V} (hx : x ∈ vs) :
    depth G vs x = 0 := by
  unfold depth
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨x, hx, Walk.nil, rfl⟩)

/-- An edge with an endpoint in the root set has edge depth `0`. -/
lemma signed_of_edgeDepth_zero (G : SimpleGraph V) (vs : Finset V) {e : Sym2 V}
    (he : ¬ ∀ x ∈ e, x ∉ vs) : edgeDepth G vs e = 0 := by
  simp only [not_forall, not_not] at he
  obtain ⟨z, hz, hzv⟩ := he
  induction e using Sym2.ind with
  | _ x y =>
    simp only [edgeDepth, Sym2.lift_mk]
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · rw [signed_of_depth_mem G vs hzv]; exact Nat.zero_min _
    · rw [signed_of_depth_mem G vs hzv]; exact Nat.min_zero _

/-- A chord inside one tree is a same-owner chord. -/
lemma signed_of_sameOwner (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (asg : V → V)
    {e : Sym2 V} (he : ¬ DiffTree H X par e) : SameOwner H X par asg e := by
  induction e using Sym2.ind with
  | _ x y =>
    have h : treeRoot H X par x = treeRoot H X par y := by
      by_contra hne
      exact he ⟨x, y, rfl, hne⟩
    exact ⟨x, y, rfl, Or.inl h⟩

/-- **Change of depth convention on an exterior chord** (forest.md §4: "Multiply the remaining sum by
`d²` to change depth conventions"): `edgeSign_H(e) = d² · edgeSign_G(e)` (EXT-FULL (2)). -/
lemma signed_of_edgeSign (hd : 1 ≤ d) (H_ext_full : ExtFullStmt d) (P : DirectedProblem V d)
    (l : List V) (par : V → Option V) {e : Sym2 V} (he : e ∈ chords (exH P l) (exX P l) par)
    (hoff : ∀ x ∈ e, x ∉ l.toFinset) :
    edgeSign (exH P l) (exX P l) d e = (d : ℝ) ^ 2 * edgeSign P.GS l.toFinset d e := by
  classical
  have hroot : ∀ x ∈ e, Rooted (exH P l) (exX P l) x := by
    have := (Finset.mem_filter.1 he).2
    exact this.2.1
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  induction e using Sym2.ind with
  | _ x y =>
    have hx := (H_ext_full P l).2.1 x (hoff x (Sym2.mem_mk_left x y))
      (hroot x (Sym2.mem_mk_left x y))
    have hy := (H_ext_full P l).2.1 y (hoff y (Sym2.mem_mk_right x y))
      (hroot y (Sym2.mem_mk_right x y))
    simp only [edgeSign, Sym2.lift_mk]
    rw [hx, hy]
    have hexp : depth (exH P l) (exX P l) x + 1 + (depth (exH P l) (exX P l) y + 1) + 1 =
        (depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 1) + 2 := by ring
    rw [hexp, pow_add (-(d : ℝ)⁻¹)
      (depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 1) 2]
    have h2 : (-(d : ℝ)⁻¹) ^ 2 = ((d : ℝ) ^ 2)⁻¹ := by rw [neg_sq, inv_pow]
    rw [h2]
    field_simp

/-- **The deterministic bound of [F11-FINAL]** (forest.md §4, last paragraph): with
`parF = extToFull X par asg`,
`|signedE| ≤ d² |S_t(parF)| + d² · depth0Count(parF) + sameW(par, asg)`. -/
theorem signed_of_det (hd : 1 ≤ d) (H_ext_full : ExtFullStmt d) (P : DirectedProblem V d)
    (l : List V) (par : V → Option V) (asg : V → V)
    (hpar : IsBFSForest (exH P l) (exX P l) par)
    (hasg : IsAssignment P.GS l.toFinset (exX P l) asg) :
    |signedE (exH P l) (exX P l) d par| ≤
      (d : ℝ) ^ 2 * |fullS P.GS d l (extToFull (exX P l) par asg)| +
        (d : ℝ) ^ 2 * depth0Count P.GS l (extToFull (exX P l) par asg) +
          sameW (exH P l) (exX P l) d par asg := by
  classical
  set parF := extToFull (exX P l) par asg with hparF
  have hF : IsBFSForest P.GS l.toFinset parF := (H_ext_full P l).2.2.1 par asg hpar hasg
  have hagree : ∀ x, x ∉ exX P l → parF x = par x := fun x hx => by
    simp only [hparF, extToFull, if_neg hx]
  have h5 := (H_ext_full P l).2.2.2.2 parF par hF hpar hagree
  -- the exterior chords are the full chords off the spine
  have hCH : chords (exH P l) (exX P l) par =
      (fullChords P.GS l parF).filter (fun e => ∀ x ∈ e, x ∉ l.toFinset) := by
    ext e
    rw [Finset.mem_filter]
    exact h5 e
  -- the sum over all exterior chords
  have hall : ∑ e ∈ chords (exH P l) (exX P l) par, edgeSign (exH P l) (exX P l) d e =
      (d : ℝ) ^ 2 * ∑ e ∈ (fullChords P.GS l parF).filter (fun e => ∀ x ∈ e, x ∉ l.toFinset),
        edgeSign P.GS l.toFinset d e := by
    rw [Finset.mul_sum]
    have : ∀ e ∈ chords (exH P l) (exX P l) par, edgeSign (exH P l) (exX P l) d e =
        (d : ℝ) ^ 2 * edgeSign P.GS l.toFinset d e := fun e he =>
      signed_of_edgeSign hd H_ext_full P l par he ((h5 e).1 he).2
    rw [Finset.sum_congr rfl this, hCH]
  -- the full chord sum splits into the off-spine part and the part meeting the spine
  have hS : fullS P.GS d l parF =
      ∑ e ∈ (fullChords P.GS l parF).filter (fun e => ∀ x ∈ e, x ∉ l.toFinset),
          edgeSign P.GS l.toFinset d e +
        ∑ e ∈ (fullChords P.GS l parF).filter (fun e => ¬ ∀ x ∈ e, x ∉ l.toFinset),
          edgeSign P.GS l.toFinset d e := by
    unfold fullS
    rw [Finset.sum_filter_add_sum_filter_not]
  -- the signed sum splits into all chords minus the chords inside one tree
  have hE : signedE (exH P l) (exX P l) d par =
      ∑ e ∈ chords (exH P l) (exX P l) par, edgeSign (exH P l) (exX P l) d e -
        ∑ e ∈ (chords (exH P l) (exX P l) par).filter (fun e => ¬ DiffTree (exH P l) (exX P l) par e),
          edgeSign (exH P l) (exX P l) d e := by
    unfold signedE
    rw [← Finset.sum_filter_add_sum_filter_not (chords (exH P l) (exX P l) par)
      (DiffTree (exH P l) (exX P l) par)]
    ring
  -- the part meeting the spine is at most the number of depth-zero chords
  have hB : |∑ e ∈ (fullChords P.GS l parF).filter (fun e => ¬ ∀ x ∈ e, x ∉ l.toFinset),
      edgeSign P.GS l.toFinset d e| ≤ depth0Count P.GS l parF := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∀ e ∈ (fullChords P.GS l parF).filter (fun e => ¬ ∀ x ∈ e, x ∉ l.toFinset),
        |edgeSign P.GS l.toFinset d e| ≤ 1 := by
      intro e he
      have h0 := signed_of_edgeDepth_zero P.GS l.toFinset (Finset.mem_filter.1 he).2
      have := abs_edgeSign_le P.GS l.toFinset hd e
      rw [h0, mul_zero, pow_zero] at this
      exact this
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold depth0Count
    have hsub : (fullChords P.GS l parF).filter (fun e => ¬ ∀ x ∈ e, x ∉ l.toFinset) ⊆
        (fullChords P.GS l parF).filter (fun e => edgeDepth P.GS l.toFinset e = 0) := by
      intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨he.1, signed_of_edgeDepth_zero P.GS l.toFinset he.2⟩
    exact_mod_cast Finset.card_le_card hsub
  -- the chords inside one tree are same-owner chords
  have hT : |∑ e ∈ (chords (exH P l) (exX P l) par).filter
      (fun e => ¬ DiffTree (exH P l) (exX P l) par e), edgeSign (exH P l) (exX P l) d e| ≤
      sameW (exH P l) (exX P l) d par asg := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun e _ => abs_edgeSign_le (exH P l) (exX P l) hd e).trans ?_
    unfold sameW
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨he.1, signed_of_sameOwner _ _ par asg he.2⟩
  -- assemble
  set A := fullS P.GS d l parF
  set B := ∑ e ∈ (fullChords P.GS l parF).filter (fun e => ¬ ∀ x ∈ e, x ∉ l.toFinset),
    edgeSign P.GS l.toFinset d e
  set T := ∑ e ∈ (chords (exH P l) (exX P l) par).filter
    (fun e => ¬ DiffTree (exH P l) (exX P l) par e), edgeSign (exH P l) (exX P l) d e
  have hkey : signedE (exH P l) (exX P l) d par = (d : ℝ) ^ 2 * A - (d : ℝ) ^ 2 * B - T := by
    rw [hE, hall]
    have : ∑ e ∈ (fullChords P.GS l parF).filter (fun e => ∀ x ∈ e, x ∉ l.toFinset),
        edgeSign P.GS l.toFinset d e = A - B := by rw [hS]; ring
    rw [this]
    ring
  have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  have hA1 := neg_abs_le A
  have hA2 := le_abs_self A
  have hB1 := neg_abs_le B
  have hB2 := le_abs_self B
  have hT1 := neg_abs_le T
  have hT2 := le_abs_self T
  have m1 := mul_le_mul_of_nonneg_left hA2 hd2
  have m2 := mul_le_mul_of_nonneg_left hA1 hd2
  have m3 := mul_le_mul_of_nonneg_left hB2 hd2
  have m4 := mul_le_mul_of_nonneg_left hB1 hd2
  have m5 := mul_le_mul_of_nonneg_left hB hd2
  rw [hkey, abs_le]
  constructor <;> nlinarith

end det

/-! ## Charges -/

/-- A quantity charged on full data, read at the full datum `extToFull X par asg` of an admissible
exterior datum, is charged on exterior data (EXT-FULL (3)). -/
theorem signed_of_pull {d : ℕ} {wt : ℕ → ℝ} {Q : PQ d FullData} (H_ext_full : ExtFullStmt d)
    (h : Charged d (fullAdm d) wt Q) :
    Charged d (extAdm d) wt
      (fun V _ _ P l a h => Q V P l (extToFull (exX P l) a.1 a.2) h) := by
  obtain ⟨c, C₁, C₂, hc, hC₂, H⟩ := h
  refine ⟨c, C₁, C₂, hc, hC₂, fun V _ _ P n hn N => ?_⟩
  obtain ⟨Z, hZ, B⟩ := H V P n hn N
  exact ⟨Z, hZ, fun w t ht hl a ha h hh =>
    B w t ht hl _ ((H_ext_full P _).2.2.1 a.1 a.2 ha.1 ha.2) h hh⟩

/-- A charged quantity scaled by a constant `K ≥ 0` is charged. -/
theorem signed_of_smul {d : ℕ} {α : Type → Type} {adm : Adm d α} {wt : ℕ → ℝ} {Q : PQ d α}
    {K : ℝ} (hK : 0 ≤ K) (h : Charged d adm wt Q) :
    Charged d adm wt (fun V _ _ P l a h => K * Q V P l a h) := by
  obtain ⟨c, C₁, C₂, hc, hC₂, H⟩ := h
  refine ⟨c, C₁, K * C₂, hc, mul_nonneg hK hC₂, fun V _ _ P n hn N => ?_⟩
  obtain ⟨Z, hZ, B⟩ := H V P n hn N
  refine ⟨Z, hZ, fun w t ht hl a ha h hh => ?_⟩
  have := mul_le_mul_of_nonneg_left (B w t ht hl a ha h hh) hK
  calc _ ≤ K * (C₂ * wt h * Z w) := this
    _ = K * C₂ * wt h * Z w := by ring

/-- **[F11-FINAL] (F11) from the full chord sum** (forest.md §4, last paragraph): "To pass to (F11),
remove the depth-zero chords and those within one exterior tree, using the short-lag and same-owner
estimates already proved. Multiply the remaining sum by `d²` to change depth conventions." Node-file
form (report §11.2): the frozen statement with the `may_assume` hypothesis `H_ext_full`. -/
theorem signed_of {d : ℕ} (hd : 2 ≤ d) (hCore : CoreStmt d) (hD0 : Depth0Stmt d)
    (hSame : SameStmt d) (H_ext_full : ExtFullStmt d) : SignedStmt d := by
  have hwt : ∀ h : ℕ, 1 ≤ h → (0 : ℝ) ≤ (fun _ : ℕ => (1 : ℝ)) h := fun _ _ => zero_le_one
  have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  have hA := signed_of_smul hd2 (signed_of_pull H_ext_full hCore)
  have hB := signed_of_smul hd2 (signed_of_pull H_ext_full hD0)
  unfold SignedStmt
  refine charged_mono ?_ (charged_add hwt (charged_add hwt hA hB) hSame)
  intro V _ _ P l a ha h _
  simp only [signedQ, fullSQ, depth0Q, sameQ]
  exact signed_of_det (by omega) H_ext_full P l a.1 a.2 ha.1 ha.2

end N

/-- **[F11-FINAL]** restated under the name of the task (`signed_of_proof`, like `condE_path_proof`,
`rev_charge_proof`, `ext_full_proof` and `f8_of_f1_proof`): the frozen statement of `signed_of` with
the `may_assume` hypothesis `H_ext_full`, type identical to `N.signed_of`. -/
theorem signed_of_proof {d : ℕ} (hd : 2 ≤ d) (hCore : CoreStmt d) (hD0 : Depth0Stmt d)
    (hSame : SameStmt d) (H_ext_full : ExtFullStmt d) : SignedStmt d :=
  N.signed_of hd hCore hD0 hSame H_ext_full

end SCForest
end CritFPTAS
