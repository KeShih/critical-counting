import CritFPTAS.SCV6Defs
import CritFPTAS.SCSparseEmitDefs

/-!
# GLUE-A, SC-V6 consumer: the S17 adapter T1 (fully proved)

Composition task GLUE-A (`reports/COMPOSITION-PLAN.md` §3, `reports/INTERFACES.md` §4 T1; scratch
`comp/Comp1.lean` C4). Imports the frozen, fully proved Defs modules `SCV6Defs` (in the root since
`b52ea96`) and `SCSparseEmitDefs` (frozen `sparseemit`, not yet in the root). **Defs-ready**; it can
enter the root together with `SCSparseEmitDefs`. No hypotheses besides the theorem's own premise.

`SCV6.S17LocalHyp d` (`SCV6Defs.lean:507`) is the `.2` projection of SPARSE-EMIT's
`SCSparseEmit.S16S17LocalStmt d` (`SCSparseEmitDefs.lean:707`), whose extra witnesses
`C_T C_f C_tilt` and extra `(S16)` conjunct are dropped. At integration:
`H_s17 := GlueA.s17LocalHyp_of_s16s17 d (SCSparseEmit.s16_s17_local hd)`.
-/

namespace CritFPTAS.GlueA

/-- **T1**: SPARSE-EMIT `(S16)+(S17)` (`SCSparseEmitDefs.lean:707`) implies SC-V6's `S17LocalHyp`
(`SCV6Defs.lean:507`). -/
theorem s17LocalHyp_of_s16s17 (d : ℕ) (h : SCSparseEmit.S16S17LocalStmt d) :
    SCV6.S17LocalHyp d := by
  intro b R m_cap τ C5 C6 C15 M hτ hC5 hC6 hC15 hM
  obtain ⟨c_v, C_T, C_f, C_tilt, C_17, hcv, hC17, H⟩ := h b R m_cap τ C5 C6 C15 M hτ hC5 hC6 hC15 hM
  refine ⟨c_v, C_17, hcv, hC17, ?_⟩
  intro t V β _ _ _ ν hν Y' F u own N K kS Aω hA hMA hRP hDom hS5 hown hcard hNs hNK hK0 hKS hgrad hkS
    hq hu Y0 hY0 hmean Rvec hR hS15
  exact (H t V β ν hν Y' F u own N K kS Aω hA hMA hRP hDom hS5 hown hcard hNs hNK hK0 hKS hgrad hkS
    hq hu Y0 hY0 hmean Rvec hR hS15).2

end CritFPTAS.GlueA
