import CritFPTAS.SCSparseDefsPlan
import CritFPTAS.SCSparseAssembly
import CritFPTAS.SCSparseN_s10_id
import CritFPTAS.SCSparseN_bilin
import CritFPTAS.SCSparseN_kfar
import CritFPTAS.SCSparseN_fw_aff
import CritFPTAS.SCSparseN_fw_zf
import CritFPTAS.SCSparseN_krow
import CritFPTAS.SCSparseN_kpath
import CritFPTAS.SCSparseN_s6_charged
import CritFPTAS.SCSparseN_s7_nb
import CritFPTAS.SCSparseN_root_paths
import CritFPTAS.SCSparseN_short_roots
import CritFPTAS.SCSparseN_zf_near
import CritFPTAS.SCSparseN_s8_decay
import CritFPTAS.SCSparseN_fw_cond
import CritFPTAS.SCSparseN_hess_cov
import CritFPTAS.SCSparseN_ma_deriv
import CritFPTAS.SCSparseN_log_seg
import CritFPTAS.SCSparseN_taylor
import CritFPTAS.SCSparseN_restore
import CritFPTAS.SCSparseN_onesite
import CritFPTAS.SCSparseN_pe_single
import CritFPTAS.SCSparseN_pe_multi
import CritFPTAS.SCSparseN_pe_ref
import CritFPTAS.SCSparseN_pv_single
import CritFPTAS.SCSparseN_pv_multi
import CritFPTAS.SCSparseN_pe_var
import CritFPTAS.SCSparseN_pe_row
import CritFPTAS.SCSparseN_core_det

/-!
# SPARSE-CORE (obligation `scsparse`): the assembly

Design report `reports/SCSPARSE-design.md` §12.6. Every node of `SCSparseNodes.lean` (22) and
`SCSparseSubNodes.lean` (6) is restated verbatim (docstring and type) and proved from its node file
`SCSparseN_<node>.lean` (`N.<node>`, or `<node>_proof` for the five round-0 nodes), its `may_assume`
hypotheses discharged by the nodes assembled before it; the targets of `SCSparse.lean` follow verbatim
with their template proofs. The upstream interfaces `SCArms.ArmsStmt d` and `SCClkRows.RootCostStmt d`
stay hypotheses of the targets (discharged in the root by `SCArms.arms_integrated`, `SCClkRows.rootcost`).
No skeleton (`SCSparseNodes`, `SCSparseSubNodes`, `SCSparse`) is imported.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCSparse

/-- **[K-ROW]** (sparse.md:72): "At depth `r` the contribution to one row is at most `Cd^{−r}` by
counting descendants." -/
theorem krow {d : ℕ} (hd : 2 ≤ d) : KRowStmt d :=
  N.krow hd

/-- **[K-PATH]** (sparse.md:72): "A directed chord in (S1) gives a simple exterior path of length
`2r+O(1)` between roots at weight within a constant factor of the indicated one. The path identifies
the chord since it contains just one." -/
theorem kpath {d : ℕ} (hd : 2 ≤ d) : KPathStmt d :=
  N.kpath hd

/-- **[S6]** (sparse.md:69–74): "`sup_i k_i^* ≤ C`, `Σ_i(k_i^*)² ≤ CZ`,
`Σ_{i≠j}e^{−η|k(i)−k(j)|}K_ij ≤ C_ηZ`. At depth `r` the contribution to one row is at most `Cd^{−r}` by
counting descendants. A directed chord in (S1) gives a simple exterior path of length `2r+O(1)` between
roots at weight within a constant factor of the indicated one. The path identifies the chord since it
contains just one. The total at that depth is at most `C(1+r)²Z` by (C4). Thus the Euclidean norms are
summable in the depth. The time difference bound follows directly from the last part of (C4)."
Interface: (C4) = `SCClkRows.RootCostStmt d` (CLOCKS-ROWS, frozen v1). May assume: [K-ROW]. -/
theorem s6_charged {d : ℕ} (hd : 2 ≤ d) (hC4 : SCClkRows.RootCostStmt d) : S6Stmt d :=
  N.s6_charged hd hC4 (krow hd) (kpath hd)

/-- **[K-FAR]** (chain.md:25): "The nominal `K` has exponentially small maximum row sum and sum of
squared rows at most `o_m(1)Z'` by summing the depth estimates of (S6) from `m` onwards." -/
theorem kfar {d : ℕ} : KFarStmt d :=
  kfar_proof

/-- **[S7]** (sparse.md:78–82): "Let `P_l` count nonbacktracking walks of length `l` in `H−D` with weight
`d^{−l}`, allowing repetitions. For `1<b<∞` fixed, after increasing `L`, `‖P_l‖_{b→b} ≤ C_be^{−c_bl}`. …
Split longer walks at multiples of `M` and discard the restriction at the joins. This gives (S7) at
`b=2`, and interpolation with bounded row and column sums gives the other exponents. All estimates persist
on further induced subgraphs." (G4 L4: Schur's test on the up/down forest operators at the needed `q`.) -/
theorem s7_nb {d : ℕ} (hd : 2 ≤ d) : S7Stmt d :=
  N.s7_nb hd

/-- **[RPC]** (sparse.md:84): "For simple paths of length `l` from any vertex ending at some root, the
count is at most `Cd^{0.7l}`. In fact there are at most `h≤1+l/L` chord traversals, each forced, and each
forest portion first goes up and then down. The total number of downward steps is at most `l/2` … Their
sum is at most `Cd^{0.2l}` for large enough `L`." -/
theorem root_paths {d : ℕ} (hd : 2 ≤ d) : RPCStmt d :=
  N.root_paths hd

/-- **[SHORT]** (sparse.md:76): "A root within a fixed radius of a chord is charged at a short failure.
Indeed the chord and its two paths to pivots have bounded length. Either they give a cycle or they connect
different pivots. In the first case follow from the assigned pivot until repetition, in the second follow
from the later pivot until repetition. In both cases there are boundedly many possibilities in a fixed
ball per such pivot." -/
theorem short_roots {d : ℕ} (hd : 2 ≤ d) : ShortStmt d :=
  N.short_roots hd

/-- **[ZF]** (sparse.md:88–96): "We prove the required uniform complex neighborhood directly in the
ordered recursion. … Choose a square root of each activity close to that at a nearest real label. This
makes an error `O(√τ)` in the inputs at the changed roots … Uniform continuity and (C5) at zero discount
give … `Σ_h|∂_{z_h}z|² ≤ (1+ε)/d` … Iterating and using Cauchy–Schwarz at fixed depth `l`, the root-path
count above bounds the contribution from those sources by `C√τ((1+ε)d^{−0.3})^{l/2}`. Choose `τ` small
enough that the total stays in the chosen neighborhood. … Every ratio denominator `1+sinh²z` stays away
from zero, so the partition function is nonzero by deletion, starting from the empty graph."
May assume: [RPC]; root: `SCGen.op_rec`, `SCAng.c5t_*`, `CritFPTAS.angular_contraction`. -/
theorem zf_near {d : ℕ} (hd : 2 ≤ d) : ZFStmt d :=
  N.zf_near hd (root_paths hd)

/-- **[S8]** (sparse.md:98–100): "If some labels at roots change from their reference values to arbitrary
values in this domain, an occupancy at an unchanged site `v` with positive reference activity changes in
logarithm by at most `Ce^{−cm}`, when all simple paths to the changed roots in the subproblem have length
at least `m`. The estimate also holds for the log variance. Compare first to the nearest real vector and
then to the reference vector. … At a changed root we only use an upper bound for the modulus of its
occupancy relative to that at the reference vector, which is constant." May assume: [ZF], [RPC]. -/
theorem s8_decay {d : ℕ} (hd : 2 ≤ d) : S8Stmt d :=
  N.s8_decay hd (zf_near hd) (root_paths hd)

/-- **[FW-AFF]** (sparse.md:19): "Thus `f_ω(u)=0` and `∂_if_ω(u)=μ_i`." -/
theorem fw_aff {d : ℕ} (hd : 2 ≤ d) : FwAffStmt d :=
  fw_aff_proof hd

/-- **[FW-ZF]** (sparse.md:13): "Use the exterior law `π` with root factors `ℓ_{u_i}`, that is, root
activities `λ_c(1−u_i)/(1+u_i/(d−1))`, and critical activities elsewhere." -/
theorem fw_zf {d : ℕ} (hd : 2 ≤ d) : FwZfStmt d :=
  fw_zf_proof hd

/-- **[FW-COND]** (sparse.md:15–17): "Given the spins `ω` on `D`, denote the remaining graph by `J`,
deleting zero activities and all forced sites. … Define `F_ω(y)=π[∏_{i∈Y}ℓ_{y_i}(σ_i)/ℓ_{u_i}(σ_i) | ω]`."
Pattern: SC-ARMS [PIN-J] (`SCArmsN_pin_J.lean`). -/
theorem fw_cond {d : ℕ} (hd : 2 ≤ d) : FwCondStmt d :=
  N.fw_cond hd

/-- **[HESS-COV]** (sparse.md:206): "For each pair first fix `y_i=u_i, y_j=u_j`. The off-diagonal
derivative `∂_ijf_ω` is the spin covariance times the differences of `X_h/ℓ_{u_h}` at the two spin values
for `h=i,j`. In particular these conversion factors are real and bounded. This computation is valid
algebraically at complex values of the other labels." May assume: [FW-ZF], [FW-AFF]. -/
theorem hess_cov {d : ℕ} (hd : 2 ≤ d) : HessCovStmt d :=
  N.hess_cov hd

/-- **[BILIN]** (sparse.md §6): "At fixed other labels the function `F_ω` is bilinear in `y_i,y_j` with
constant term understood. Thus `F_ω∂_{ij}F_ω−∂_iF_ω∂_jF_ω` is independent of both." -/
theorem bilin : BilinStmt :=
  bilin_proof

/-- **[S10]** (sparse.md:150): "With just the predecessor removed the occupancy would be
`p_h^*=p_{v_h}/(1−p_{v_{h−1}})`. Substitution of these latter factors gives positive product
`V(p_i)∏_{h=1}^mp_h^* = √(V(p_i)V(p_j))∏_{e∈Γ}k(e)`." -/
theorem s10_id : S10Stmt :=
  s10_id_proof

/-- **[MA-DERIV]** (G4 L7): "`F_ω` is a polynomial, multiaffine in finitely many variables"; sparse.md:66
"The bounds in (S5) follow by integration on straight segments." -/
theorem ma_deriv : MADerivStmt :=
  N.ma_deriv

/-- **[LOG-SEG]** (G4 L7; sparse.md:96 "The convex label domain therefore admits the specified
logarithm"). -/
theorem log_seg : LogSegStmt :=
  N.log_seg ma_deriv

/-- **[TAYLOR]** (sparse.md:66): "The bounds in (S5) follow by integration on straight segments."
May assume: [LOG-SEG]. -/
theorem taylor : TaylorStmt :=
  N.taylor log_seg ma_deriv

/-- **[RESTORE]** (sparse.md §6, quoted in `RestoreStmt`): "Vary the coordinates other than `i` along a
straight segment and then vary `i` by the affine formula. … Hence one can take
`E_ij=E'_ij+C(s_i+s_j)(K_ij+E'_ij)` (`i≠j`), `E_ii=s_i²` … This proves (S4) and (S5) even at the hard
labels by continuity." May assume: [BILIN]. -/
theorem restore : RestoreStmt :=
  N.restore ma_deriv

/-- **[ONE-SITE]** (sparse.md:100): "Also, altering one root label arbitrarily within the domain changes
`F_ω` by a ratio of modulus between two positive constants. … This also bounds every score `|∂_if_ω|` by a
constant." May assume: [ZF], [FW-ZF], [FW-AFF]. -/
theorem onesite {d : ℕ} (hd : 2 ≤ d) : OneSiteStmt d :=
  N.onesite hd (zf_near hd)

/-- **[PE-SINGLE]** (sparse.md §5, one crossing): "Altogether the error from using (S10) at reference
occupancies is at most `Cg_xg_y(e^{C'(α_x+α_y)}−1)`. When an arm is unusable, a zero term costs only the
corresponding nominal weight. … Keeping the parity sign of the path gives exactly (S1)." -/
theorem pe_single {d : ℕ} (hd : 2 ≤ d) : PESingleStmt d :=
  N.pe_single hd (s7_nb hd) (root_paths hd)

/-- **[PE-MULTI]** (sparse.md §5, two or more crossings): "Thus the absolute sum over all multiple
crossings, with the supremum separately for each pair, is at most `CΣ_{t≥1}e^{c_*t/2}⟨h_t,M_th_t⟩ ≤ CB_ω`.
This proves the total estimate in (S13)." -/
theorem pe_multi {d : ℕ} (hd : 2 ≤ d) : PEMultiStmt d :=
  N.pe_multi hd (s7_nb hd) (root_paths hd)

/-- **[PE-REF]** = PE(b) (sparse.md §5, single crossings: "Altogether the error from using (S10) at
reference occupancies is at most `Cg_xg_y(e^{C'(α_x+α_y)}−1)`. When an arm is unusable, a zero term costs
only the corresponding nominal weight. To sum these errors and replace `g_x,g_y` by
`c_id^{−r(x)},c_jd^{−r(y)}`, use `|uv−ab| ≤ C(|u²−a²|+|v²−b²|)` … Keeping the parity sign of the path gives
exactly (S1)"; multiple crossings: "the absolute sum over all multiple crossings … is at most
`CΣ_{t≥1}e^{c_*t/2}⟨h_t,M_th_t⟩ ≤ CB_ω`"). Planned sub-nodes (report §4.3): (S11), (S12), (S14).
May assume: [HESS-COV], [S10], [S7], [RPC], [S8], [ZF]; root `SCGen.op_cov`, `SCGen.op_isVacTree`. -/
theorem pe_ref {d : ℕ} (hd : 2 ≤ d) : PERefStmt d :=
  N.pe_ref hd (pe_single hd) (pe_multi hd) (hess_cov hd)

/-- **[PV-SINGLE]** (sparse.md §5): "Thus (S8) controls the changes in the logarithms of the initial
variance and all the path occupancies by `C(α_x+α_y)` in sum." (chain.md (R1): "costs at most
`Ce^{−cm}(α_x+α_y)`".) -/
theorem pv_single {d : ℕ} (hd : 2 ≤ d) : PVSingleStmt d :=
  N.pv_single hd (s8_decay hd) (zf_near hd) (root_paths hd) (s7_nb hd)

/-- **[PV-MULTI]** (sparse.md §5): "each segment costs at most a constant in multiplying the reference
absolute path weight to dominate the complex one, including all possible zero occupancies. Consequently
all changes together cost at most `Ce^{Ct/L}` since `k_* ≤ 1+t/L`." -/
theorem pv_multi {d : ℕ} (hd : 2 ≤ d) : PVMultiStmt d :=
  N.pv_multi hd (s8_decay hd) (zf_near hd) (root_paths hd) (s7_nb hd)

/-- **[PE-VAR]** = PE(a) (sparse.md (S13): "`E'_ij=sup_{y:y_i=u_i,y_j=u_j}|∂_ijf_ω(y)−N_ij|`,
`Σ_{i≠j}E'_ij ≤ CB_ω`"; §5: "Thus (S8) controls the changes in the logarithms of the initial variance and
all the path occupancies by `C(α_x+α_y)` in sum … each segment costs at most a constant in multiplying the
reference absolute path weight to dominate the complex one … Consequently all changes together cost at
most `Ce^{Ct/L}`"; chain.md (R1) for the decay `e^{−cm}`). May assume as [PE-REF]. -/
theorem pe_var {d : ℕ} (hd : 2 ≤ d) : PEVarStmt d :=
  N.pe_var hd (pv_single hd) (pv_multi hd) (hess_cov hd) (zf_near hd)

/-- **[PE-ROW]** (sparse.md §5, last paragraph): "For the row estimate of (S13) one can avoid all arm
comparisons. For any number of crossings the reference product contributes at most `Ce^{−cl}` to the row
at a fixed path length `l`, by Cauchy–Schwarz with (C5) and the root-path count of §2. Use the same order
for all targets from this root. The complex product is bounded pointwise by `Ce^{Cl/L}` times the same
reference product as just proved, uniformly over choices at the other labels. Thus there is a common
bounded row sum." May assume: [HESS-COV], [RPC], [S8], [ZF]. -/
theorem pe_row {d : ℕ} (hd : 2 ≤ d) : PERowStmt d :=
  N.pe_row hd (hess_cov hd) (s7_nb hd) (root_paths hd) (s8_decay hd) (zf_near hd)

/-- **[CORE-DET]** (glue; sparse.md §§1–6 at one observation): `E'_ij` is the supremum of
`|∂_ijf_ω(y) − N_ij|` over the domain with `y_i=u_i, y_j=u_j` (bounded by [PE-ROW] and `|N| ≤ K`);
[PE-REF] and [PE-VAR] at `m = 0` give `Σ E' ≤ CB_ω`; [RESTORE] gives (S4) and its separated form
(rows of `K` by [K-ROW] + [K-FAR], rows of `E'` by [PE-ROW] at `m`); [TAYLOR] gives (S5); [ONE-SITE] the
nonvanishing, one-site and score clauses; PE(a) is `min(Ev, 2Rw)`. -/
theorem core_det {d : ℕ} (hd : 2 ≤ d) (hR : RestoreStmt) (hT : TaylorStmt) (hO : OneSiteStmt d)
    (hPR : PERefStmt d) (hPV : PEVarStmt d) (hPW : PERowStmt d) (hK : KRowStmt d) (hKF : KFarStmt d)
    (hA : FwAffStmt d) : CoreDetStmt d :=
  N.core_det hd hR hT hO hPR hPV hPW hK hKF hA

/-- **SPARSE-CORE** (sparse.md §§1–6). -/
theorem sparse_core {d : ℕ} (hd : 2 ≤ d) (hA : SCArms.ArmsStmt d)
    (hC4 : SCClkRows.RootCostStmt d) : SparseCoreStmt d :=
  sparse_core_of_nodes hd hA (s6_charged hd hC4)
    (core_det hd restore taylor (onesite hd) (pe_ref hd) (pe_var hd) (pe_row hd) (krow hd) kfar
      (fw_aff hd))

/-- **PE** (merge M-9). -/
theorem sparse_PE {d : ℕ} (hd : 2 ≤ d) (hA : SCArms.ArmsStmt d)
    (hC4 : SCClkRows.RootCostStmt d) : SparsePEStmt d :=
  pe_of_core (sparse_core hd hA hC4)

/-- **(S6)**. -/
theorem sparse_S6 {d : ℕ} (hd : 2 ≤ d) (hC4 : SCClkRows.RootCostStmt d) : SparseS6Stmt d :=
  ⟨krow hd, s6_charged hd hC4⟩

/-- **(S7)**. -/
theorem sparse_S7 {d : ℕ} (hd : 2 ≤ d) : S7Stmt d := s7_nb hd

/-- **The root-path count** of sparse §2. -/
theorem sparse_rootPaths {d : ℕ} (hd : 2 ≤ d) : RPCStmt d := root_paths hd

/-- **The complex neighbourhood** of sparse §2. -/
theorem sparse_ZF {d : ℕ} (hd : 2 ≤ d) : ZFStmt d := zf_near hd

/-- **(S8)**. -/
theorem sparse_S8 {d : ℕ} (hd : 2 ≤ d) : S8Stmt d := s8_decay hd

/-- **Roots near chords** (sparse §2). -/
theorem sparse_short {d : ℕ} (hd : 2 ≤ d) : ShortStmt d := short_roots hd

/-- **(S10)**. -/
theorem sparse_S10 : S10Stmt := s10_id

/-- **`F_ω` is the conditional expectation** (sparse §1). -/
theorem sparse_Fw_cond {d : ℕ} (hd : 2 ≤ d) : FwCondStmt d := fw_cond hd

end SCSparse
end CritFPTAS
