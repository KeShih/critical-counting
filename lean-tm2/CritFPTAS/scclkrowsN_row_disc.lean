import CritFPTAS.SCClkRowsRd
import CritFPTAS.scclkrowsN_rdn_intwpow
import CritFPTAS.scclkrowsN_rdn_chain
import CritFPTAS.scclkrowsN_rdn_c14o
import CritFPTAS.scclkrowsN_rdn_c14d
import CritFPTAS.scclkrowsN_rdn_term
import CritFPTAS.scclkrowsN_rdn_ss
import CritFPTAS.scclkrowsN_rdn_lls

/-!
# scclkrows node `row_disc` (ROW-DISC), plan v2: the glue of the seven sub-nodes

**Status: glue (sorry-free once the seven sub-node files are).** The frozen statement
`RowDiscStmt d` (`SCClkRowsNodes.lean:576`; node-file signature of
`frozen/scclkrows/plan/PlanSigs.lean` with the twelve `may_assume` hypotheses) is
`NP.row_disc_of_nodes` (sorry-free, `SCClkRowsRd.lean` §N) applied to the five plan-v2 nodes
`rdn_c14o`, `rdn_c14d`, `rdn_term`, `rdn_ss`, `rdn_lls`, which take the helpers `rdn_intwpow`,
`rdn_chain` and a subset of this node's `may_assume` hypotheses. Everything of the round-1 node file
except its `sorry` lives in `SCClkRowsRd.lean` (verbatim). Design report:
`reports/SCCLKROWS-design.md` §14.

Prepared by the round-2 planner (2026-12-23) at
`scratch/scclkrows/plan2/scclkrowsN_row_disc.next.lean`; tested
against sorry stubs of the seven sub-nodes in a scratch farm (rc 0, `cmp_sigs` `match: 1`, full
signature identical to `PlanSigs.lean`). To be copied over `lean/CritFPTAS/scclkrowsN_row_disc.lean`
by the assembler when the seven sub-node files are sorry-free.
-/

set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

/-- **[ROW-DISC]** (frozen statement `RowDiscStmt`, `SCClkRowsNodes.lean:576`, signature copied
verbatim from `frozen/scclkrows/plan/PlanSigs.lean` with the twelve `may_assume` hypotheses;
clocks.md §5: "Split only the source of the long product in (C9). At a row `v` the part with the
large source has squared row norm on `𝓑` bounded by `C(TV')(v)` by testing against a unit vector
and using (C13)–(C14) … the total squared norm of the remaining entries of row `v` on a target set
`U ⊂ 𝓑∖{v}` is at most `C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)`"). -/
theorem row_disc_proof {d : ℕ} (hd : 2 ≤ d) (hop : OpCovStmt)
    (H_covpoint : CovPointStmt d)
    (H_covsum_row : CovSumRowStmt d)
    (H_descMass_ball : DescMassStmt d)
    (H_mrow_sq_le : MrowSqStmt d)
    (H_mrow_allLen : MrowAllLenStmt d)
    (H_intW_sq_le : IntWSqStmt d)
    (H_firstHolder : FirstHolderStmt d)
    (H_c6 : C6Stmt d)
    (H_c11 : C11Stmt d)
    (H_c12_GT : C12GTStmt d)
    (H_c12_act : C12ActStmt d)
    (H_dyadic_cs : DyadicCSStmt) : RowDiscStmt d := by
  have Hpow : RdIntWPowStmt d := rdn_intwpow hd
  have Hchain : RdChainStmt d := rdn_chain hd Hpow
  exact row_disc_of_nodes hd H_intW_sq_le H_c11 H_c12_GT H_c12_act
    (rdn_c14o hd H_covpoint H_covsum_row H_mrow_allLen H_intW_sq_le)
    (rdn_c14d hd H_mrow_sq_le H_mrow_allLen H_intW_sq_le)
    (rdn_term hd H_covpoint H_mrow_sq_le H_mrow_allLen H_intW_sq_le H_firstHolder H_dyadic_cs
      Hpow Hchain)
    (rdn_ss hd H_covpoint H_mrow_sq_le H_mrow_allLen H_intW_sq_le H_firstHolder H_dyadic_cs
      Hpow Hchain)
    (rdn_lls hd H_covpoint H_mrow_sq_le H_mrow_allLen H_intW_sq_le H_firstHolder H_dyadic_cs
      Hpow Hchain)

/-- **[ROW-DISC]** under its plan name (node-file convention, report §11.2). -/
theorem row_disc {d : ℕ} (hd : 2 ≤ d) (hop : OpCovStmt)
    (H_covpoint : CovPointStmt d)
    (H_covsum_row : CovSumRowStmt d)
    (H_descMass_ball : DescMassStmt d)
    (H_mrow_sq_le : MrowSqStmt d)
    (H_mrow_allLen : MrowAllLenStmt d)
    (H_intW_sq_le : IntWSqStmt d)
    (H_firstHolder : FirstHolderStmt d)
    (H_c6 : C6Stmt d)
    (H_c11 : C11Stmt d)
    (H_c12_GT : C12GTStmt d)
    (H_c12_act : C12ActStmt d)
    (H_dyadic_cs : DyadicCSStmt) : RowDiscStmt d :=
  row_disc_proof hd hop H_covpoint H_covsum_row H_descMass_ball H_mrow_sq_le H_mrow_allLen
    H_intW_sq_le H_firstHolder H_c6 H_c11 H_c12_GT H_c12_act H_dyadic_cs

end NP
end SCClkRows
end CritFPTAS
