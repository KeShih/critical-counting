import CritFPTAS.SCCubeCalc
import CritFPTAS.SCCubeDefsDet
import CritFPTAS.SCCubeDefsPlace
import CritFPTAS.SCCubeDefsTies
import CritFPTAS.sncubeN_cube_ibp
import CritFPTAS.sncubeN_piola
import CritFPTAS.sncubeN_cof_face
import CritFPTAS.sncubeN_cube_jac_zero
import CritFPTAS.sncubeN_det_diag_add
import CritFPTAS.sncubeN_rho_moment
import CritFPTAS.sncubeN_k10_phase
import CritFPTAS.sncubeN_partSum_split
import CritFPTAS.sncubeN_b20_small
import CritFPTAS.sncubeN_b20_of_small
import CritFPTAS.sncubeN_m2_mono
import CritFPTAS.sncubeN_m2_step
import CritFPTAS.sncubeN_m2_path
import CritFPTAS.sncubeN_m2_peel
import CritFPTAS.sncubeN_m2_super
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# SNCUBE: final assembly of the frozen statements (obligation `sncube`, round 1)

Design: `formalization/reports/SCCUBE-design.md` §10 (round-1 proving plan; §10.4 is this
assembly) and the round log "§12 Assembly".

**Provenance.** Everything from the first `namespace CritFPTAS.SCCube` on is the concatenation of
the bodies of the three frozen round-1 skeletons, **verbatim** (statements, binder names,
docstrings, `variable` lines, `open … in` modifiers, and the existing proofs of `k10_unphased`,
`k10`, `b20`, `b21`, `m2_core`, `m2`), in the order `SCCubeDet.lean`
(sha256 `3a60562deb7147babc17caa329fc169bc3023fe4b5da802cbf97ad734811aa3b`), `SCCubePlace.lean`
(`6d2d47920341e46d79d36511fff409b7d47a4e525a59f8c671f4bb4dcd39def1`), `SCCubeTies.lean`
(`27a9d5085476eefbe42151a9a290440a3830ebb59979fdf79c6b977fe7cbc8dd`); verbatim copies in
`frozen/sncube/` and `formalization/frozen-snapshots/sncube/`.  The
only change is that each of the 15 proof bodies `sorry` is replaced by an application of the node
theorem `<name>_node` (template `frozen-snapshots/sncube/plan/SCCubeNodeTemplates.lean`, proved in
`lean/CritFPTAS/sncubeN_<name>.lean`).  This file never imports a skeleton (`SCCubeDet`,
`SCCubePlace`, `SCCubeTies`); it restates their 21 declarations under the same names.

**`may_assume` discharge** (file order is a topological order of the assumption DAG):
`cube_jac_zero` ← `cube_ibp`, `piola`, `cof_face` (the `C²` hypothesis weakened to `C¹` for
`cof_face` by `ContDiff.of_le`); `k10_phase` ← `det_diag_add`, `rho_moment`;
`PlacementSys.b20_small`, `PlacementSys.b20_of_small` ← `PlacementSys.partSum_split`;
`TieData.m2_path` ← `m2_mono`, `m2_step`; `TieData.m2_peel` ← `m2_mono`, `m2_step`, `m2_path`.
The round-0 compositions are unchanged: `k10` ← `k10_unphased` (← `cube_jac_zero`), `k10_phase`;
`b20` ← `b20_small`, `b20_of_small`; `b21` ← `b20`; `m2_core` ← `m2_super`, `m2_peel`;
`m2` ← `m2_core` (with the proved `m2_split`, `m2_class1` of `SCCubeDefsTies`).

**No `sorry`.** All 15 nodes are proved, so the targets (K10) `k10`, (B20) `PlacementSys.b20`,
(B21) `PlacementSys.b21`, (M2) `TieData.m2` and every other restated declaration are sorry-free
with axioms `[propext, Classical.choice, Quot.sound]` (round log §12).  The only hypotheses are
those of the frozen statements themselves.
-/



namespace CritFPTAS.SCCube

open Finset MeasureTheory

variable {Q ι : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq ι]

/-! ## Sub-nodes of CUBE-JAC (frozen round 1) -/

/-- **Node CUBE-IBP** (`projection.md:167`: "On the face of the first coordinate the displacement
component vanishes. … The integral assertion follows by integration by parts."): a `C¹` function
that vanishes on the two faces `u_q ∈ {0,1}` of the cube has `∫_{[0,1]^Q} ∂_q G = 0`. -/
theorem cube_ibp (G : (Q → ℝ) → ℂ) (hG : ContDiff ℝ 1 G) (q : Q)
    (hface : ∀ u, u ∈ unitCube Q → (u q = 0 ∨ u q = 1) → G u = 0) :
    ∫ u in unitCube Q, pderiv G q u = 0 := by
  exact cube_ibp_node G hG q hface

/-- **Node PIOLA** (`projection.md:167`: "Each nonconstant minor is the divergence, over its
selected coordinates, of the first row's displacement times its cofactors. Derivatives of the
cofactors cancel by equality of mixed derivatives and antisymmetry."): for `C²` functions `F_k` and
any coordinate map `σ`, the cofactor row `j ↦ adj(M)_{j,i₀} = cof(M)_{i₀,j}` of
`M = [∂_{σ l} F_k]_{k,l}` is divergence-free: `Σ_j ∂_{σ j} adj(M)_{j,i₀} = 0`. -/
theorem piola {J : Type*} [Fintype J] [DecidableEq J] (σ : J → Q) (F : J → (Q → ℝ) → ℂ)
    (hF : ∀ i, ContDiff ℝ 2 (F i)) (i₀ : J) (u : Q → ℝ) :
    ∑ j, pderiv (fun v => (Matrix.of fun k l => pderiv (F k) (σ l) v).adjugate j i₀) (σ j) u =
      0 := by
  exact piola_node σ F hF i₀ u

/-- **Node COF-FACE** (`projection.md:167`: "On a different selected face the cofactor includes a
row of tangential derivatives of that face's component, all zero."): if each `F_k` vanishes on the
faces `u_{σ k} ∈ {0,1}` of the cube (`σ` injective), then at every point of the cube on a face
`u_{σ j} ∈ {0,1}` with `j ≠ i₀`, the cofactor `adj(M)_{j,i₀}` of `M = [∂_{σ l} F_k]` vanishes. -/
theorem cof_face {J : Type*} [Fintype J] [DecidableEq J] (σ : J → Q) (hσ : Function.Injective σ)
    (F : J → (Q → ℝ) → ℂ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hface : ∀ i u, u ∈ unitCube Q → (u (σ i) = 0 ∨ u (σ i) = 1) → F i u = 0)
    (i₀ j : J) (hj : j ≠ i₀) (u : Q → ℝ) (hu : u ∈ unitCube Q)
    (hσj : u (σ j) = 0 ∨ u (σ j) = 1) :
    (Matrix.of fun k l => pderiv (F k) (σ l) u).adjugate j i₀ = 0 := by
  exact cof_face_node σ hσ F hF hface i₀ j hj u hu hσj

/-! ## The frozen round-0 nodes and the target -/

/-- **Node CUBE-JAC** (`projection.md:163`: "Each nonconstant minor is the divergence, over its
selected coordinates, of the first row's displacement times its cofactors. Derivatives of the
cofactors cancel by equality of mixed derivatives and antisymmetry. On the face of the first
coordinate the displacement component vanishes. On a different selected face the cofactor includes
a row of tangential derivatives of that face's component, all zero."): for a nonempty family of
`C²` functions `F_i` with distinct own coordinates `σ i`, each vanishing on the two faces
`u_{σ i} ∈ {0,1}` of the cube, `∫_{[0,1]^Q} det[∂_{σ j} F_i] du = 0`. -/
theorem cube_jac_zero {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] (σ : J → Q)
    (hσ : Function.Injective σ) (F : J → (Q → ℝ) → ℂ) (hF : ∀ i, ContDiff ℝ 2 (F i))
    (hface : ∀ i u, u ∈ unitCube Q → (u (σ i) = 0 ∨ u (σ i) = 1) → F i u = 0) :
    ∫ u in unitCube Q, (Matrix.of fun i j : J => pderiv (F i) (σ j) u).det = 0 := by
  exact cube_jac_zero_node σ hσ F hF hface (fun G hG q hf => cube_ibp G hG q hf)
    (fun i₀ u => piola σ F hF i₀ u)
    (fun i₀ j hj u hu hσj => cof_face σ hσ F (fun i => (hF i).of_le (by norm_num)) hface i₀ j hj u hu hσj)

set_option maxHeartbeats 650000 in
/-- **Node K10-UNPHASED** (`projection.md:163`: "The integral over the cube of the Jacobian
determinant of the identity plus the displacement … is one. … Multiply by `∏_i(1+s_iY_i)` and take
the coefficient using every `s_i`. Each selected matrix row uses a different `i`, assigning its
distinct coordinate to `q_i`. This gives a principal determinant of `B_i(q_i,q_j)` with remaining
factors `Y_i`."): `∏_{i∈I} Y_i = ∫_{[0,1]^Q} Σ_{J⊆I} ∏_{I∖J} Y_i Σ_{(q_i) distinct}
det[B_i(q_i,q_j)] du`.  Proof (round 0, PROVED modulo `cube_jac_zero`): the `J = ∅` term
integrates to `∏ Y` (volume one); every other term is a `cube_jac_zero` integral with
`F_i = −V_{i,q_i}`. -/
theorem k10_unphased (I : Finset ι) (Y : ι → ℂ) (V : ι → Q → (Q → ℝ) → ℂ)
    (hV : ∀ i q, ContDiff ℝ 2 (V i q))
    (hface : ∀ i q u, u ∈ unitCube Q → (u q = 0 ∨ u q = 1) → V i q u = 0) :
    ∏ i ∈ I, Y i = ∫ u in unitCube Q, k10Plain I Y (fun i q e => Bmat V i q e u) := by
  classical
  have hcontB : ∀ i q e, Continuous (fun u => Bmat V i q e u) := fun i q e =>
    (continuous_pderiv (hV i q) e).neg
  have hdetcont : ∀ (J : Finset ι) (σ : J → Q),
      Continuous (fun u => plainDet (fun i q e => Bmat V i q e u) J σ) := by
    intro J σ
    unfold plainDet
    refine Continuous.matrix_det ?_
    exact continuous_pi fun i => continuous_pi fun j => hcontB _ _ _
  have hint : ∀ (J : Finset ι) (σ : J → Q),
      Integrable (fun u => plainDet (fun i q e => Bmat V i q e u) J σ)
        (volume.restrict (unitCube Q)) := fun J σ => (hdetcont J σ).integrableOn_Icc
  have hvol : volume.real (unitCube Q) = 1 := by
    simp [unitCube, Measure.real, Real.volume_Icc_pi]
  unfold k10Plain
  rw [integral_finsetSum _ fun J _ => (Integrable.const_mul
    (integrable_finsetSum _ fun σ _ => hint J σ) _)]
  rw [Finset.sum_eq_single (∅ : Finset ι) (fun J _ hJ => ?_)
    (fun h => absurd (Finset.empty_mem_powerset I) h)]
  · -- the empty family of rows: `∏ Y · vol = ∏ Y`
    have hdet : ∀ σ : (∅ : Finset ι) → Q,
        plainDet (fun i q e => Bmat V i q e (0 : Q → ℝ)) ∅ σ = 1 := fun σ => Matrix.det_isEmpty
    have hall : (injOut (∅ : Finset ι) : Finset ((∅ : Finset ι) → Q)) = Finset.univ := by
      ext σ
      simp only [injOut, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Function.injective_of_subsingleton σ
    have hsum : ∀ u : Q → ℝ, ∑ σ ∈ (injOut (∅ : Finset ι) : Finset ((∅ : Finset ι) → Q)),
        plainDet (fun i q e => Bmat V i q e u) ∅ σ = 1 := by
      intro u
      rw [hall]
      have : ∀ σ : (∅ : Finset ι) → Q, plainDet (fun i q e => Bmat V i q e u) ∅ σ = 1 :=
        fun σ => Matrix.det_isEmpty
      simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      simp
    simp_rw [hsum, mul_one, Finset.sdiff_empty]
    rw [setIntegral_const, hvol, one_smul]
  · -- a nonempty family of rows integrates to zero
    rw [integral_const_mul, integral_finsetSum _ fun σ _ => hint J σ, Finset.sum_eq_zero, mul_zero]
    intro σ hσ
    have hinj : Function.Injective σ := (Finset.mem_filter.1 hσ).2
    have : Nonempty J := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hJ
      exact ⟨⟨x, hx⟩⟩
    have hz := cube_jac_zero σ hinj (fun i u => -V i (σ i) u) (fun i => (hV i (σ i)).neg)
      (fun i u hu hf => by rw [hface i (σ i) u hu hf, neg_zero])
    refine Eq.trans ?_ hz
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [plainDet, Bmat]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    rw [pderiv_neg]

/-! ## Sub-nodes of K10-PHASE (frozen round 1) -/

/-- **Node DET-DIAG-SPLIT** (`projection.md:167`: "Indeed expand in principal minors … Split off
fixed points of its permutation as diagonal terms."): the principal-minor expansion
`det(diag d + A) = Σ_s (∏_{i ∉ s} d_i) det A[s,s]`. -/
theorem det_diag_add {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (d : n → R)
    (A : Matrix n n R) :
    (Matrix.diagonal d + A).det =
      ∑ s : Finset n, (∏ i ∈ sᶜ, d i) * (A.submatrix (Subtype.val : s → n) Subtype.val).det := by
  exact det_diag_add_node d A

/-- **Node RHO-MOMENT** (`projection.md:145`: "Let `ρ_q` be independent complex variables with
`Eρ_q = 1, Eρ_q^j = 0` for all integers `j ≥ 2`"; `projection.md:167`: "In the expectation one may
multiply every used output by its `ρ_q`, allowing diagonal terms to choose coordinates freely, since
any repetition has expectation zero."): for a monomial of total degree at most `N`,
`E ∏_q ρ_q^{m_q}` is `1` if no coordinate repeats and `0` otherwise. -/
theorem rho_moment {K N : ℕ} (p : Fin K → ℝ) (W : Fin K → ℂ) (hlaw : PhaseLaw K N p W)
    (m : Q → ℕ) (hm : ∑ q, m q ≤ N) :
    rhoAvg p W (fun ρ => ∏ q, ρ q ^ m q) = if ∀ q, m q ≤ 1 then 1 else 0 := by
  exact rho_moment_node p W hlaw m hm

/-- **Node K10-PHASE** (`projection.md:163`: "Split off fixed points of its permutation as diagonal
terms. In the expectation one may multiply every used output by its `ρ_q`, allowing diagonal terms
to choose coordinates freely, since any repetition has expectation zero. Summing the fixed points
into their individual `Y_i`'s gives `Y'_i`, and the remaining permutation has no fixed points."):
at fixed `u` (any matrices `B_i`), `E_ρ[(K10) summand] = ` the unphased sum. -/
theorem k10_phase (I : Finset ι) (Y : ι → ℂ) (B : ι → Q → Q → ℂ) {K : ℕ} (p : Fin K → ℝ)
    (W : Fin K → ℂ) (hlaw : PhaseLaw K I.card p W) :
    rhoAvg p W (fun ρ => k10Sum I Y B ρ) = k10Plain I Y B := by
  exact k10_phase_node I Y B p W hlaw (fun J' d A => det_diag_add d A)
    (fun m hm => rho_moment p W hlaw m hm)

/-- **(K10)** (`proof/projection.md` §3, verbatim in the module docstring): for constants `Y_i`,
`C²` vector fields `V_i` whose `q`-th components vanish on the faces `u_q ∈ {0,1}` of the cube, and
i.i.d. phases with `Eρ = 1`, `Eρ^b = 0` (`2 ≤ b ≤ |I|`),
`∏_{i∈I} Y_i = E_{u,ρ} Σ_{J⊆I} ∏_{i∈I∖J} Y'_i Σ_{(q_i:i∈J) distinct} det[ρ_{q_i} B_i°(q_i,q_j)]`. -/
theorem k10 (I : Finset ι) (Y : ι → ℂ) (V : ι → Q → (Q → ℝ) → ℂ)
    (hV : ∀ i q, ContDiff ℝ 2 (V i q))
    (hface : ∀ i q u, u ∈ unitCube Q → (u q = 0 ∨ u q = 1) → V i q u = 0)
    {K : ℕ} (p : Fin K → ℝ) (W : Fin K → ℂ) (hlaw : PhaseLaw K I.card p W) :
    ∏ i ∈ I, Y i =
      ∫ u in unitCube Q, rhoAvg p W (fun ρ => k10Sum I Y (fun i q e => Bmat V i q e u) ρ) := by
  rw [k10_unphased I Y V hV hface]
  congr 1
  funext u
  exact (k10_phase I Y (fun i q e => Bmat V i q e u) p W hlaw).symm

end CritFPTAS.SCCube



namespace CritFPTAS.SCCube

open Finset

namespace PlacementSys

variable {Site Item : Type*} [Fintype Site] [DecidableEq Site] [Fintype Item] [DecidableEq Item]
variable (S : PlacementSys Site Item)

open Classical in
/-- **Node PS-SPLIT** (frozen round 1; `placement.md:23–29`: "To see this separate terms
containing `C`, then delete its incompatible items one at a time from the denominator list." and
"Fix the selected items in `𝓑`. The remaining items are deleted only by `X` and the supports of
these selected items."): splitting a placement sum along a set `B` of items — the allowed
placements of `L` are exactly the allowed `B' ⊆ L ∩ B` joined with the allowed placements of the
items of `L ∖ B` that conflict with no member of `B'`.  (`B = {C}` gives
`Z(L) = Z(L∖C) + a_C Z(L∖N[C])` for `C ∈ L`.) -/
theorem partSum_split (a : Item → ℂ) (L B : Finset Item) :
    S.partSum a L = ∑ B' ∈ (L ∩ B).powerset.filter S.Allowed,
      (∏ C ∈ B', a C) *
        S.partSum a ((L \ B).filter (fun C => ∀ C' ∈ B', ¬ S.conflict C C')) := by
  exact S.partSum_split_node a L B

/-- **Node B20-SMALL** (`placement.md:23–25`): "The other items have loads `q_i⁰ ≤ δ` at every
site. For a sublist `A` of these others let `Z₀(A)` be its unrestricted partition sum. For
`C ∈ A` the ratios `r_C(A) = Z₀(A)/Z₀(A∖{C}) − 1` are well defined and `|r_C(A)| ≤ v_C`. …
`|log(1+r_C(A)) − a_C| ≤ 4v_C Σ_{i∈S_C} q_i⁰`. Telescope to obtain
`|Z₀(A)| ≤ exp(Re Σ_{C∈A} a_C + 4Q)`."  Stated with the loads of `L` itself (monotone in `L`),
for `δ ≤ 1/8`, `2δ ≤ η`. -/
theorem b20_small (a : Item → ℂ) (w : Item → ℝ) (hw : ∀ C, ‖a C‖ ≤ w C) (η δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (hδη : 2 * δ ≤ η) (L : Finset Item)
    (hload : ∀ i, S.load η w L i ≤ δ) :
    ‖S.partSum a L‖ ≤ Real.exp ((∑ C ∈ L, a C).re + 4 * S.Qsum η w L) := by
  exact S.b20_small_node a w hw η δ hδ0 hδ hδη L hload (fun L' B => S.partSum_split a L' B)

/-- **Node B20-REDUCE** (`placement.md:21–22, 27–31`): "Put in a set `𝓑` all items meeting a site
with `q_i > δ`, so `Σ_{C∈𝓑} v_C ≤ Q/δ`. … Fix the selected items in `𝓑`. The remaining items are
deleted only by `X` and the supports of these selected items. The lost linear terms therefore cost
at most `Q/δ + δ|X| + δ Σ_selected |S_C|` relative to the full linear sum. The last term is paid by
using `v_C` for the selected items, whose set sum is bounded by `exp(Q/δ)`."  Stated as the
reduction of the general bound to the small-load bound (`hsmall`, the conclusion of
`b20_small`). -/
theorem b20_of_small (a : Item → ℂ) (w : Item → ℝ) (hw : ∀ C, ‖a C‖ ≤ w C) (η δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (hδη : 4 * δ ≤ η)
    (hsmall : ∀ L : Finset Item, (∀ i, S.load η w L i ≤ δ) →
      ‖S.partSum a L‖ ≤ Real.exp ((∑ C ∈ L, a C).re + 4 * S.Qsum η w L))
    (X : Finset Site) (Del : Finset Item) (hDel : ∀ C ∈ Del, (S.supp C ∩ X).Nonempty) :
    ‖S.partSum a (Finset.univ \ Del)‖ ≤
      Real.exp ((∑ C, a C).re + (4 + 2 / δ) * S.Qsum η w Finset.univ + δ * X.card) := by
  exact S.b20_of_small_node a w hw η δ hδ0 hδ hδη hsmall X Del hDel
    (fun L' B => S.partSum_split a L' B)

/-- **(B20)** (`proof/placement.md` §1, verbatim in the module docstring): for every `η > 0`, the
placement sum after deletions of items meeting `X` satisfies
`|Z| ≤ exp(Re Σ_C a_C + C_η Q + η|X|)`, the linear sum and `Q` over the entire optional list,
`C_η = b20C η`. -/
theorem b20 (a : Item → ℂ) (w : Item → ℝ) (hw : ∀ C, ‖a C‖ ≤ w C) (η : ℝ) (hη : 0 < η)
    (X : Finset Site) (Del : Finset Item) (hDel : ∀ C ∈ Del, (S.supp C ∩ X).Nonempty) :
    ‖S.partSum a (Finset.univ \ Del)‖ ≤
      Real.exp ((∑ C, a C).re + b20C η * S.Qsum η w Finset.univ + η * X.card) := by
  set δ := min (1 / 8 : ℝ) (η / 4) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 8 := min_le_left _ _
  have hδη4 : δ ≤ η / 4 := min_le_right _ _
  have h := S.b20_of_small a w hw η δ hδ0 hδ1 (by linarith)
    (fun L hL => S.b20_small a w hw η δ hδ0 hδ1 (by linarith) L hL) X Del hDel
  refine h.trans (Real.exp_le_exp.2 ?_)
  have hX : δ * X.card ≤ η * X.card :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  simp only [b20C, ← hδdef]
  linarith

/-- **(B21)** (`proof/placement.md` §2, verbatim in the module docstring): polynomial weights
bounded by `w_C` on the unit polydisk, with the difference bound and degree `≤ D` per variable on
every allowed placement product; at `b_i = max(1, αH_i)`,
`|Z(b)| ≤ exp(Re Σ_C a_C(0) + (C_η+1)Q + η|X| + (1+D)α² Σ_i H_i²)`. -/
theorem b21 (a : Item → MvPolynomial Site ℂ) (w : Item → ℝ) (η α : ℝ) (hη : 0 < η)
    (hα : 0 < α) (H : Site → ℝ) (hH : ∀ i, 0 ≤ H i) (D : ℕ)
    (hw : ∀ C (z : Site → ℂ), (∀ i, ‖z i‖ ≤ 1) → ‖MvPolynomial.eval z (a C)‖ ≤ w C)
    (hdiff : ∀ C (z : Site → ℂ), (∀ i, ‖z i‖ ≤ 1) →
      ‖MvPolynomial.eval z (a C) - MvPolynomial.eval 0 (a C)‖ ≤
        w C * ∑ i ∈ S.supp C, min 1 (α * H i))
    (hdeg : ∀ A : Finset Item, S.Allowed A → ∀ i, MvPolynomial.degreeOf i (∏ C ∈ A, a C) ≤ D)
    (X : Finset Site) (Del : Finset Item) (hDel : ∀ C ∈ Del, (S.supp C ∩ X).Nonempty) :
    ‖MvPolynomial.eval (fun i => ((max 1 (α * H i) : ℝ) : ℂ)) (S.partSumPoly a (Finset.univ \ Del))‖ ≤
      Real.exp ((∑ C, MvPolynomial.eval 0 (a C)).re + (b20C η + 1) * S.Qsum η w Finset.univ +
        η * X.card + (1 + D) * α ^ 2 * ∑ i, H i ^ 2) := by
  classical
  have hw0 : ∀ C, 0 ≤ w C := fun C => le_trans (norm_nonneg _) (hw C 0 (by simp))
  set R0 := (∑ C, MvPolynomial.eval 0 (a C)).re + (b20C η + 1) * S.Qsum η w Finset.univ +
    η * X.card + α ^ 2 * ∑ i, H i ^ 2 with hR0
  -- the bound on the polydisk, from (B20) and B21-LINEAR
  have hdisk : ∀ z : Site → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖MvPolynomial.eval z (S.partSumPoly a (Finset.univ \ Del))‖ ≤ Real.exp R0 := by
    intro z hz
    have hev : MvPolynomial.eval z (S.partSumPoly a (Finset.univ \ Del)) =
        S.partSum (fun C => MvPolynomial.eval z (a C)) (Finset.univ \ Del) := by
      simp only [partSumPoly, partSum, map_sum, map_prod]
    rw [hev]
    refine (S.b20 (fun C => MvPolynomial.eval z (a C)) w (fun C => hw C z hz) η hη X Del
      hDel).trans (Real.exp_le_exp.2 ?_)
    have hlin := S.b21_linear a w η α hη.le hα H hH z hw0
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => hdiff C z hz))
    rw [hR0]
    linarith
  have hdegZ : ∀ i, MvPolynomial.degreeOf i (S.partSumPoly a (Finset.univ \ Del)) ≤ D := by
    intro i
    unfold partSumPoly
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun A hA => ?_)
    exact hdeg A (Finset.mem_filter.1 hA).2 i
  have hg := poly_growth _ D hdegZ (Real.exp R0) hdisk (fun i => ((max 1 (α * H i) : ℝ) : ℂ))
  refine hg.trans ?_
  have hb : ∀ i, max 1 ‖(((max 1 (α * H i) : ℝ)) : ℂ)‖ = max 1 (α * H i) := by
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    exact max_eq_right (le_max_left _ _)
  simp_rw [hb]
  have hprod : ∏ i, (max 1 (α * H i)) ^ D ≤ Real.exp (D * (α ^ 2 * ∑ i, H i ^ 2)) := by
    calc ∏ i, (max 1 (α * H i)) ^ D ≤ ∏ i, Real.exp (D * (α * H i) ^ 2) :=
          Finset.prod_le_prod₀ (fun i _ => pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
            fun i _ => max_pow_le_exp _ (mul_nonneg hα.le (hH i)) D
      _ = Real.exp (D * (α ^ 2 * ∑ i, H i ^ 2)) := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  calc Real.exp R0 * ∏ i, (max 1 (α * H i)) ^ D ≤ Real.exp R0 * Real.exp (D * (α ^ 2 * ∑ i, H i ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp ((∑ C, MvPolynomial.eval 0 (a C)).re + (b20C η + 1) * S.Qsum η w Finset.univ +
        η * X.card + (1 + D) * α ^ 2 * ∑ i, H i ^ 2) := by
        rw [← Real.exp_add, hR0]
        congr 1
        ring

end PlacementSys

end CritFPTAS.SCCube



namespace CritFPTAS.SCCube

open Finset

namespace TieData

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
variable (D : TieData Name Comp)

/-! ## Sub-nodes of M2-CORE (frozen round 1) -/

/-- **Node M2-MONO** (`ties.md` §1: "An admissible selection must be closed under `J`." and "All
unordered collections of these groups cost at most `exp(Ca²ℰ)` by ordering the distinct occurrences
before discarding restrictions."): fixing in addition a `J`-closed set of names `R` disjoint from
`T` only removes admissible selections, so `Z(T ∪ R) ≤ Z(T)`. -/
theorem m2_mono (T R : Finset Name) (hR : ∀ i ∈ R, D.J i ∈ R) (hTR : Disjoint T R) :
    D.total23 (T ∪ R) ≤ D.total23 T := by
  exact D.m2_mono_node T R hR hTR

/-- **Node M2-STEP** (`ties.md` §1: "For the proof first sum connected groups under the ties
containing only components of classes 2 and 3." and "Each name occurs at most once"): for a name
`x ∉ T`, either `x` is unused (then so is `J x`, and this case is impossible when `J x ∈ T`), or
exactly one selected component contains `x`: a one-name component (total `g_x`) or a two-name
component `{x, y}`, `y ∉ T` (total `≤ K_{xy}`); removing it leaves an admissible selection for the
enlarged fixed set. -/
theorem m2_step (T : Finset Name) (x : Name) (hx : x ∉ T) :
    D.total23 T ≤ (if D.J x ∈ T then 0 else D.total23 (T ∪ {x, D.J x})) +
      D.gVec x * D.total23 (insert x T) +
      ∑ y ∈ Finset.univ \ T, D.Kmat x y * D.total23 (T ∪ {x, y}) := by
  exact D.m2_step_node T x hx

/-- **Node M2-PATH** (`ties.md` §1: "Any remaining path leaves a name in `S` and terminates at
class 2 or at another name in `S`. Put `u = Σ_{l≥0} J(KJ)^l g`, `D = Σ_{l≥0} J(KJ)^l`."): for any
nonnegative supersolutions `u ≥ Jg + JKu`, `Dm ≥ JKJ + JK·Dm` and an open fixed name `s`
(`s ∈ T`, `J s ∉ T`), following the path that must start at `J s`:
`Z(T) ≤ u_s Z(T ∪ {Js}) + Σ_{t ∈ T open, t ≠ s} Dm_{st} Z(T ∪ {Js, Jt})`. -/
theorem m2_path (u : Name → ℝ) (Dm : Name → Name → ℝ) (hu0 : ∀ x, 0 ≤ u x)
    (hD0 : ∀ x y, 0 ≤ Dm x y)
    (hu : ∀ s, D.gVec (D.J s) + ∑ y, D.Kmat (D.J s) y * u y ≤ u s)
    (hD : ∀ s t, D.Kmat (D.J s) (D.J t) + ∑ y, D.Kmat (D.J s) y * Dm y t ≤ Dm s t)
    (T : Finset Name) (s : Name) (hs : s ∈ T) (hJs : D.J s ∉ T) :
    D.total23 T ≤ u s * D.total23 (insert (D.J s) T) +
      ∑ t ∈ (T.filter (fun t => D.J t ∉ T)).erase s, Dm s t * D.total23 (T ∪ {D.J s, D.J t}) := by
  exact D.m2_path_node (fun T R hR hTR => D.m2_mono T R hR hTR) (fun T x hx => D.m2_step T x hx)
    u Dm hu0 hD0 hu hD T s hs hJs

/-- **Node M2-PEEL** (`ties.md` §1: "Orient each path between two names in `S` from the earlier in
an arbitrary total order. Allowing the other end a vacant choice, the product bound is
`∏_{i∈S}(1+u_i+Σ_{j∈S}D_ij)`" and "All unordered collections of these groups cost at most
`exp(Ca²ℰ)` by ordering the distinct occurrences before discarding restrictions."): for any
nonnegative supersolutions `u, Dm` (and `K_{i,Ji} = 0`),
`Z(S) ≤ ∏_{s∈S}(1 + u_s + Σ_{t∈S} Dm_{st}) · exp(½ Σ_x (g_x u_x + Σ_y K_{xy}(u_x u_y + Dm_{xy})))`.
(The free groups are peeled one `J`-pair at a time, from the member with the smaller summand,
hence the factor `½`.) -/
theorem m2_peel (u : Name → ℝ) (Dm : Name → Name → ℝ) (hu0 : ∀ x, 0 ≤ u x)
    (hD0 : ∀ x y, 0 ≤ Dm x y) (hKJ : ∀ i, D.Kmat i (D.J i) = 0)
    (hu : ∀ s, D.gVec (D.J s) + ∑ y, D.Kmat (D.J s) y * u y ≤ u s)
    (hD : ∀ s t, D.Kmat (D.J s) (D.J t) + ∑ y, D.Kmat (D.J s) y * Dm y t ≤ Dm s t)
    (S : Finset Name) :
    D.total23 S ≤ (∏ s ∈ S, (1 + u s + ∑ t ∈ S, Dm s t)) *
      Real.exp ((1 / 2) * ∑ x, (D.gVec x * u x + ∑ y, D.Kmat x y * (u x * u y + Dm x y))) := by
  exact D.m2_peel_node (fun T R hR hTR => D.m2_mono T R hR hTR) (fun T x hx => D.m2_step T x hx)
    u Dm hu0 hD0 hKJ hu hD (fun T s hs hJs => D.m2_path u Dm hu0 hD0 hu hD T s hs hJs) S

/-- **Node M2-SUPER** (`ties.md` §1: "Thus `‖u‖₂ ≤ a√ℰ/(1−a)`, `‖D‖ ≤ (1−a)^{-1}`." and "A path with
`l` intermediate class 3 components costs at most `gᵀJ(KJ)^l g ≤ a^{l+2}ℰ`. Oriented cycles of length
`l` cost at most `tr((KJ)^l)`. For `l=1` this is zero. For `l≥2` bound two factors in
Hilbert–Schmidt norm and the others in operator norm, giving `a^lℰ`."): under (M1) there are
nonnegative supersolutions `u ≥ Jg + JKu`, `Dm ≥ JKJ + JK·Dm` with `‖u‖² ≤ 4a²ℰ`, `gᵀu ≤ 2a²ℰ`,
`uᵀKu ≤ 4a³ℰ`, `Σ_{x,y} K_{xy}Dm_{xy} ≤ 2a²ℰ` and `vᵀ Dm w ≤ 2a‖v‖‖w‖` (`a ≤ 1/2`). -/
theorem m2_super (a E : ℝ) (h : D.M1Hyp a E) :
    ∃ (u : Name → ℝ) (Dm : Name → Name → ℝ), (∀ x, 0 ≤ u x) ∧ (∀ x y, 0 ≤ Dm x y) ∧
      (∀ s, D.gVec (D.J s) + ∑ y, D.Kmat (D.J s) y * u y ≤ u s) ∧
      (∀ s t, D.Kmat (D.J s) (D.J t) + ∑ y, D.Kmat (D.J s) y * Dm y t ≤ Dm s t) ∧
      ∑ x, u x ^ 2 ≤ 4 * a ^ 2 * E ∧
      ∑ x, D.gVec x * u x ≤ 2 * a ^ 2 * E ∧
      ∑ x, ∑ y, D.Kmat x y * (u x * u y) ≤ 4 * a ^ 3 * E ∧
      ∑ x, ∑ y, D.Kmat x y * Dm x y ≤ 2 * a ^ 2 * E ∧
      ∀ v w : Name → ℝ, ∑ s, ∑ t, v s * Dm s t * w t ≤
        2 * a * Real.sqrt (∑ s, v s ^ 2) * Real.sqrt (∑ t, w t ^ 2) := by
  exact D.m2_super_node a E h

/-! ## The frozen node M2-CORE (round 0) and the target (M2) -/

/-- **Node M2-CORE** (`ties.md` §1, proof): "For the proof first sum connected groups under the
ties containing only components of classes 2 and 3. A path with `l` intermediate class 3
components costs at most `gᵀJ(KJ)^l g ≤ a^{l+2}ℰ`. Oriented cycles of length `l` cost at most
`tr((KJ)^l)`. … Fix the class 1 components and let `S` be the set of their names and the extra
prescribed names. Any remaining path leaves a name in `S` and terminates at class 2 or at another
name in `S`. … `∏_{i∈S}(1 + u_i + Σ_{j∈S} D_ij) ≤ exp(√|S|‖u‖₂ + |S|‖D‖) ≤ C_*^{|S|} exp(Ca²ℰ)`."
With the W-D constants (`a ≤ 1/2`): the class-2/3 total with boundary `S` is at most
`C_*^{|S|} e^{3aℰ}`. -/
theorem m2_core (a E : ℝ) (h : D.M1Hyp a E) (S : Finset Name) :
    D.total23 S ≤ tieCstar ^ S.card * Real.exp (3 * a * E) := by
  -- round 1: assembled from the sub-nodes `m2_super` and `m2_peel` (statement unchanged)
  obtain ⟨u, Dm, hu0, hD0, hu, hD, hu2, hgu, hKu, hKD, hDop⟩ := D.m2_super a E h
  have hP := D.m2_peel u Dm hu0 hD0 h.KJ hu hD S
  have ha0 := h.ha0
  have ha := h.ha
  have hE : 0 ≤ E := le_trans zero_le_one h.hE
  set s : ℝ := (S.card : ℝ) with hs
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  -- the product over `S`
  have hprod : ∏ t ∈ S, (1 + u t + ∑ t' ∈ S, Dm t t') ≤
      Real.exp (∑ t ∈ S, u t + ∑ t ∈ S, ∑ t' ∈ S, Dm t t') := by
    have hnn : ∀ t, 0 ≤ u t + ∑ t' ∈ S, Dm t t' := fun t =>
      add_nonneg (hu0 t) (Finset.sum_nonneg fun t' _ => hD0 t t')
    calc ∏ t ∈ S, (1 + u t + ∑ t' ∈ S, Dm t t')
        = ∏ t ∈ S, (1 + (u t + ∑ t' ∈ S, Dm t t')) :=
          Finset.prod_congr rfl fun t _ => by ring
      _ ≤ Real.exp (∑ t ∈ S, (u t + ∑ t' ∈ S, Dm t t')) := Real.prod_one_add_le_exp_sum S hnn
      _ = Real.exp (∑ t ∈ S, u t + ∑ t ∈ S, ∑ t' ∈ S, Dm t t') := by
          rw [Finset.sum_add_distrib]
  -- `Σ_{t∈S} u_t ≤ √|S| · r`, `r = ‖u‖`
  set r := Real.sqrt (∑ x, u x ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 ≤ 4 * a ^ 2 * E := by
    rw [hr, Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)]; exact hu2
  have hX : ∑ t ∈ S, u t ≤ Real.sqrt s * r := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ)) u
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun x _ _ => sq_nonneg _
  -- `Σ_{t,t'∈S} Dm ≤ 2a|S|` from the operator bound with indicator vectors
  have hY : ∑ t ∈ S, ∑ t' ∈ S, Dm t t' ≤ 2 * a * s := by
    have h1 := hDop (fun t => if t ∈ S then 1 else 0) (fun t => if t ∈ S then 1 else 0)
    have hind : ∑ t, ((if t ∈ S then (1 : ℝ) else 0)) ^ 2 = s := by
      simp [hs, Finset.sum_ite_mem]
    have hlhs : ∑ t, ∑ t', (if t ∈ S then (1 : ℝ) else 0) * Dm t t' *
        (if t' ∈ S then (1 : ℝ) else 0) = ∑ t ∈ S, ∑ t' ∈ S, Dm t t' := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun t _ ht => by simp [ht])]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun t' _ ht' => by simp [ht'])]
      refine Finset.sum_congr rfl fun t' ht' => ?_
      simp [ht, ht']
    rw [hlhs, hind] at h1
    calc ∑ t ∈ S, ∑ t' ∈ S, Dm t t' ≤ 2 * a * Real.sqrt s * Real.sqrt s := h1
      _ = 2 * a * s := by rw [mul_assoc, Real.mul_self_sqrt hs0]
  -- the free-part exponent
  have hF : (1 / 2) * ∑ x, (D.gVec x * u x + ∑ y, D.Kmat x y * (u x * u y + Dm x y)) ≤
      3 * a ^ 2 * E := by
    have e : ∑ x, (D.gVec x * u x + ∑ y, D.Kmat x y * (u x * u y + Dm x y)) =
        ∑ x, D.gVec x * u x + ∑ x, ∑ y, D.Kmat x y * (u x * u y) +
          ∑ x, ∑ y, D.Kmat x y * Dm x y := by
      rw [add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    have ha3 : 4 * a ^ 3 * E ≤ 2 * a ^ 2 * E := by
      have : 4 * a ^ 3 * E = (2 * a) * (2 * a ^ 2 * E) := by ring
      rw [this]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    linarith
  -- assemble
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  have hAMGM : Real.sqrt s * r ≤ 3 / 2 * s + r ^ 2 / 6 := by
    nlinarith [sq_nonneg (3 * Real.sqrt s - r)]
  have hexp : ∑ t ∈ S, u t + ∑ t ∈ S, ∑ t' ∈ S, Dm t t' +
      (1 / 2) * ∑ x, (D.gVec x * u x + ∑ y, D.Kmat x y * (u x * u y + Dm x y)) ≤
      5 / 2 * s + 3 * a * E := by
    have hYs : 2 * a * s ≤ s := by nlinarith
    have hlast : 3 * a ^ 2 * E + (2 / 3) * a ^ 2 * E ≤ 3 * a * E := by
      have : a ^ 2 * E ≤ (1 / 2) * a * E := by
        have : a ^ 2 * E = a * (a * E) := by ring
        rw [this]; nlinarith [mul_nonneg ha0.le hE]
      nlinarith
    nlinarith
  calc D.total23 S ≤ (∏ t ∈ S, (1 + u t + ∑ t' ∈ S, Dm t t')) *
        Real.exp ((1 / 2) * ∑ x, (D.gVec x * u x + ∑ y, D.Kmat x y * (u x * u y + Dm x y))) := hP
    _ ≤ Real.exp (∑ t ∈ S, u t + ∑ t ∈ S, ∑ t' ∈ S, Dm t t') *
        Real.exp ((1 / 2) * ∑ x, (D.gVec x * u x + ∑ y, D.Kmat x y * (u x * u y + Dm x y))) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ ≤ Real.exp (5 / 2 * s + 3 * a * E) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 hexp
    _ = tieCstar ^ S.card * Real.exp (3 * a * E) := by
        rw [Real.exp_add, tieCstar, ← Real.exp_nat_mul, hs]
        congr 2
        ring

/-- **(M2)** (`proof/ties.md` §1, verbatim in the module docstring), with the W-D constants
`C_* = e^{5/2}`, `C = 4`, `a ≤ 1/2`: under (M1), admissible unordered selections with the `h = |F|`
fixed names `F` have total at most `C_*^h e^{4aℰ}`. -/
theorem m2 (a E : ℝ) (h : D.M1Hyp a E) (F : Finset Name) :
    D.total F ≤ tieCstar ^ F.card * Real.exp (4 * a * E) := by
  classical
  have hC1 : 1 ≤ tieCstar := Real.one_le_exp (by norm_num)
  have hC0 : 0 ≤ tieCstar := le_trans zero_le_one hC1
  refine (D.m2_split F).trans ?_
  have hterm : ∀ A ∈ (Finset.univ.filter (fun c => D.cls c = .abs)).powerset,
      (∏ c ∈ A, D.w c) * D.total23 (F ∪ A.biUnion D.names) ≤
        (tieCstar ^ F.card * Real.exp (3 * a * E)) *
          ∏ c ∈ A, D.w c * tieCstar ^ (D.names c).card := by
    intro A _
    have hw : 0 ≤ ∏ c ∈ A, D.w c := Finset.prod_nonneg fun c _ => D.w_nonneg c
    have hcard : (F ∪ A.biUnion D.names).card ≤ F.card + ∑ c ∈ A, (D.names c).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    calc (∏ c ∈ A, D.w c) * D.total23 (F ∪ A.biUnion D.names)
        ≤ (∏ c ∈ A, D.w c) * (tieCstar ^ (F ∪ A.biUnion D.names).card * Real.exp (3 * a * E)) :=
          mul_le_mul_of_nonneg_left (D.m2_core a E h _) hw
      _ ≤ (∏ c ∈ A, D.w c) * (tieCstar ^ (F.card + ∑ c ∈ A, (D.names c).card) *
            Real.exp (3 * a * E)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hC1 hcard) (Real.exp_pos _).le) hw
      _ = (tieCstar ^ F.card * Real.exp (3 * a * E)) *
            ∏ c ∈ A, D.w c * tieCstar ^ (D.names c).card := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add]
          ring
  calc ∑ A ∈ (Finset.univ.filter (fun c => D.cls c = .abs)).powerset,
        (∏ c ∈ A, D.w c) * D.total23 (F ∪ A.biUnion D.names)
      ≤ ∑ A ∈ (Finset.univ.filter (fun c => D.cls c = .abs)).powerset,
          (tieCstar ^ F.card * Real.exp (3 * a * E)) *
            ∏ c ∈ A, D.w c * tieCstar ^ (D.names c).card := Finset.sum_le_sum hterm
    _ = (tieCstar ^ F.card * Real.exp (3 * a * E)) *
          ∑ A ∈ (Finset.univ.filter (fun c => D.cls c = .abs)).powerset,
            ∏ c ∈ A, D.w c * tieCstar ^ (D.names c).card := by rw [Finset.mul_sum]
    _ ≤ (tieCstar ^ F.card * Real.exp (3 * a * E)) * Real.exp (a * E) :=
        mul_le_mul_of_nonneg_left (D.m2_class1 a E h.class1)
          (mul_nonneg (pow_nonneg hC0 _) (Real.exp_pos _).le)
    _ = tieCstar ^ F.card * Real.exp (4 * a * E) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

end TieData

end CritFPTAS.SCCube
