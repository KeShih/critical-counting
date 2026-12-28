import CritFPTAS.SCGenAPI

/-!
# SCGEN node `Ef_sub_erase` (obligation `sngen`, OPF family, round 1 parallel proving)

Proof of the frozen statement `CritFPTAS.SCGen.Ef_sub_erase` (`SCGenOrdPathFun.lean:61`, node
**OPF-STEP**; `may_assume`: none).  Node-file convention of `reports/SCGEN-design.md` §12.2:
imports the sorry-free family module `CritFPTAS.SCGenAPI` only (never the template
`SCGenOrdPathFun`), namespace `CritFPTAS.SCGen.N`, the family's `open`/`variable` lines.

Source (template docstring, quoted): "**OPF-STEP** deleting one vertex (sparse §4 "the occupation
at `v_h` with its predecessor removed"): `E_T f − E_{T−u} f = p_u Δ_T(u, f)` for `u ∈ T`."
`proof/sparse.md` §4: "Fix orders at each subproblem of a descent from `i`, the same for all
targets. A contribution of an ordered simple path … is `(−1)^m V(p_i)∏_{h=1}^m p_h^ord`."

Proof: split the numerator of `E_T f` on `σ_u` (`sum_split b hu f`):
`Σ_T w f = A + b_u B` with `A = Σ_{T−u} w f`, `B = Σ_{T−N[u]} w f(· ∪ {u})`, and
`Z_T = Z_{T−u} + b_u Z_{T−N[u]}` (`Zf_delete b hu`); with `p_u = b_u Z_{T−N[u]} / Z_T`
(`occf_self b hu`) both sides equal `b_u (B Z_{T−u} − A Z_{T−N[u]}) / (Z_{T−u} Z_T)`;
`field_simp`, `ring` (pattern `occf_total`, `occf_sub_erase` of `SCGenOrdPath`).

Reused (exact names): `CritFPTAS.SCGen.Ef`, `CritFPTAS.SCGen.opDeltaF` (SCGenAPI);
`CritFPTAS.SCGen.sum_split`, `CritFPTAS.SCGen.Zf_delete`, `CritFPTAS.SCGen.occf_self`,
`CritFPTAS.SCGen.delN_subset` (SCGenOrdPath); Mathlib `Finset.erase_subset`,
`Finset.Subset.refl`, `field_simp`, `ring`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCGen.N

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {K : Type*} [Field K]

/-- **OPF-STEP** deleting one vertex (sparse §4 "the occupation at `v_h` with its predecessor
removed"): `E_T f − E_{T−u} f = p_u Δ_T(u, f)` for `u ∈ T`.  (Proof of the frozen statement
`CritFPTAS.SCGen.Ef_sub_erase`, `SCGenOrdPathFun.lean:61`; type verbatim.) -/
theorem Ef_sub_erase_proof (b : V → K) {T : Finset V} {u : V} (hu : u ∈ T) (f : Finset V → K)
    (hZ : ∀ R ⊆ T, Zf G b R ≠ 0) :
    Ef G b T f - Ef G b (T.erase u) f = occf G b T u * opDeltaF G b T u f := by
  have hT : Zf G b T ≠ 0 := hZ T (Subset.refl T)
  have hTu : Zf G b (T.erase u) ≠ 0 := hZ _ (erase_subset u T)
  have hTN : Zf G b (delN G T u) ≠ 0 := hZ _ delN_subset
  have hsplit := sum_split (G := G) b hu f
  have hdel := Zf_delete (G := G) b hu
  unfold opDeltaF Ef
  rw [occf_self b hu, hsplit]
  rw [hdel] at hT ⊢
  field_simp
  ring

/-- **OPF-STEP** deleting one vertex: `E_T f − E_{T−u} f = p_u Δ_T(u, f)` for `u ∈ T`.  (Node
name of the §12.2 convention, used by the assembly `sngenFinal` as `N.Ef_sub_erase`; type verbatim
the frozen statement.) -/
theorem Ef_sub_erase (b : V → K) {T : Finset V} {u : V} (hu : u ∈ T) (f : Finset V → K)
    (hZ : ∀ R ⊆ T, Zf G b R ≠ 0) :
    Ef G b T f - Ef G b (T.erase u) f = occf G b T u * opDeltaF G b T u f :=
  Ef_sub_erase_proof b hu f hZ

end CritFPTAS.SCGen.N
