import CritFPTAS.SCBatchesStmts

/-!
# SC-OVERLAP (obligation `scoverlap`): definitions and frozen statements (sorry-free)

Spin-core cluster **SC-OVERLAP** (`reports/simplify/phase0/CORRECTED-DAG.md` row `SC-OVERLAP`):
`proof/overlap.md` (D1)–(D7), proving (P13) of `proof/cuts.md:126` for the batches coefficients
`SCBatches.rowCoef`. Design log: `formalization/reports/SCOVERLAP-design.md`. This module holds
only fixed definitions and the `Prop` forms of the frozen node and target statements (P16).

Objects (source lines in the docstrings):
* tests (overlap.md:19–25): `Tst`, `tval`, `tfail` (`B(F)`), `bfac` (`𝓑_ε`), `TstOK`;
* the tested rows (overlap.md:3, cuts.md:12–22, :62, :117): `TRow`;
* the simple-path mass of (D1): `spW`; the (P13) functional `Xsum`;
* occurrences of the coefficient side (overlap.md:103, :117–121): `Occ`.

Frozen statements: `D1Stmt`, `D2Stmt`, `CutSideStmt` ((D3), §3.1), `CoefCertFor`/`CoefStmt`
((D4)–(D6), §§3.2–3.3), `DomFor`/`D7Stmt` ((D7), §4), `P13For`, and the target `P13OvStmt`.

Interface hypotheses (frozen upstream `Prop`s, used by reference): CUTS-PRE `SCCutsPre.P4Stmt`,
`P6Stmt`, `P7Stmt`, `CutMarkovStmt` (`SCCutsPreStmts.lean` sha256 `f6a23d61…`, proved in the root);
SC-BATCHES `SCBatches.J5Stmt`, `J7Stmt`, `J8Stmt`, `J11Stmt`, `HbBridgeStmt` and definitions
`rowCoef`, `HBValid`, `BatSet`, `RowOK` (`SCBatchesStmts.lean` sha256 `85e723dc…`,
`SCBatchesDefs.lean` sha256 `7f0a357f…`) are **INTERFACE-PENDING** (`LOCAL_WORKFLOW.md` §4c;
SC-BATCHES round 0 has not had its statement review yet). Root theorems are used directly.

Sub-splits (agy repair 2026-12-25, report §12):
* `[CUT]` → `CutRpStmt`, `CutD3Stmt`, `CutExcStmt`, `CutBiasStmt`, `CutCountStmt` (using fixed
  definitions `cutBranch`, `cutTstList`, `cutBadLeaf`, `cutExc`, `cutRpW`; assembled by
  `cutSide_of` in `SCOverlapAsm`);
* `[COEF]` → `CoefProvStmt`, `CoefD5Stmt`, `D4ProvStmt` (`coef_d4`), `CoefPrefixStmt`,
  `CoefJ11Stmt`, `CoefOccStmt` (using fixed definitions `jointCancel`, `h2ShellBound`,
  `h2RoughBound`, `weakPtBound`, `rootWeakBound`; assembled by `coef_of` in `SCOverlapAsm`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCOverlap

/-! ## Tests (overlap.md §2) -/

/-- A test (overlap.md:19–20): the forward prediction at the dart `tl → hd` on the branch `br`
(a forward cut at `hd` excluding `tl`; its boundary is the shell), at scale `sc`. -/
structure Tst (V : Type) (d : ℕ) where
  tl : V
  hd : V
  br : SCCutsPre.Cut V d
  sc : ℕ

section tests

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `F = p − p_v^*` (overlap.md:20): `p = 1/d` minus the occupancy of `hd` given `σ_tl = 0` and the
actual shell spins. -/
def tval (μ : (V → Bool) → ℝ) (t : Tst V d) (σ : V → Bool) : ℝ :=
  (d : ℝ)⁻¹ - SCCutsPre.condE μ (insert t.tl (SCCutsPre.bdry d t.br)) (SCCutsPre.occB t.hd)
    (Function.update σ t.tl false)

/-- `B(F) = 1{|F| > (1+s)^{-2}}` (overlap.md:25). -/
def tfail (μ : (V → Bool) → ℝ) (t : Tst V d) (σ : V → Bool) : ℝ :=
  if (((1 : ℝ) + t.sc) ^ 2)⁻¹ < |tval μ t σ| then 1 else 0

/-- `𝓑_ε(𝒯) = 1 + Σ_s d^{εs} Σ_{F∈𝒯_s} B(F)` (overlap.md:44–48), for a list of tests. -/
def bfac (ε : ℝ) (μ : (V → Bool) → ℝ) (L : List (Tst V d)) (σ : V → Bool) : ℝ :=
  1 + (L.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum

end tests

section graph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- Admissible test (overlap.md:20–23): strict interior critical, leaf distances in
`[c₃s, C₃s]` (vacant leaves included), balance `Kt`, bounded multiplicity (from `IsCut`), bias
`|s_{av} − p| ≤ C d^{-c₃s}` with `s_{av}` the occupancy in `G − a` (cuts.md:73). -/
structure TstOK (lam : V → ℝ) (c3 C3 Cbias : ℝ) (Kt : ℕ) (t : Tst V d) : Prop where
  sc_pos : 1 ≤ t.sc
  cut : SCCutsPre.IsCut G d t.hd (some t.tl) t.br
  bal : SCCutsPre.IsBal d (some t.tl) Kt t.br
  dep_lo : ∀ k ∈ SCCutsPre.relDepths d (some t.tl) t.br [], c3 * (t.sc : ℝ) ≤ k
  dep_hi : ∀ k ∈ SCCutsPre.relDepths d (some t.tl) t.br [], (k : ℝ) ≤ C3 * t.sc
  crit : ∀ γ ∈ t.br.S, lam (t.br.lab γ) = lamc d
  bias : |SCClock.hcOcc G lam (univ.erase t.tl) t.hd - (d : ℝ)⁻¹| ≤
    Cbias * (d : ℝ) ^ (-(c3 * (t.sc : ℝ)))

/-- A tested row (overlap.md:3; cuts.md:12–22 for (P2), :62 for (P3)): a (P1) cut in `G`, geodesic
in the ambient graph `Gm` (`G` or `H = G − P`), full or forward at the row's dart, with
`n = ⌈log_d 1/V_i⌉`, `V_i ≤ V(x)`, (P11), strict interior off the obstruction set `O`; simple paths
avoiding `O` after the start lie in `Gm`. -/
structure TRow (Kb Ccut : ℕ) (δ : ℝ) (O : Finset V) (W : V → ℝ) (Gm : SimpleGraph V) (a x : V)
    (pre : Option V) (n : ℕ) (Vi : ℝ) (T : SCCutsPre.Cut V d) : Prop where
  adm : SCCutsPre.IsAdmCut G d Gm Kb Ccut x pre n Vi T
  pre_ok : pre = none ∨ pre = some a
  n_eq : n = SCTransport.rIdx d Vi
  vi_pos : 0 < Vi
  vi_le : Vi ≤ SCCutsPre.Vc G d W x
  comp : SCCutsPre.Comparable G d δ W x n
  gm_le : Gm ≤ G
  gm_adj : ∀ u v, G.Adj u v → v ∉ O → (u ∉ O ∨ u = x) → Gm.Adj u v
  int_out : ∀ γ ∈ T.S, γ ≠ [] → T.lab γ ∉ O

/-- The simple-path mass of length `l` from `x` to `z` avoiding `O` after the start (the routes of
(D1), overlap.md:9; cuts.md:124 "`γ` ranges over simple paths"). -/
def spW (O : Finset V) (x z : V) (l : ℕ) : ℝ :=
  ∑ γ ∈ (Walks.pfrom G x).filter
      (fun γ => γ.length = l + 1 ∧ γ.getLastD x = z ∧ ∀ y ∈ γ.tail, y ∉ O),
    ((d : ℝ)⁻¹) ^ l

/-- The (P13) functional (cuts.md:126): `Σ_{i,γ}|c_{iγ}|Γ_{i,z(γ)}` with `Γ_{iz} = |Δ_zM_i|`. -/
def Xsum (sl : Walks.SlotLabel G d) (P : SCBatches.HBProv d) (lam : V → ℝ) (c0 : ℝ) (K R0 : ℕ)
    (W : V → ℝ) (O : Finset V) {ι : Type} [Fintype ι] (a x : ι → V) (T : ι → SCCutsPre.Cut V d)
    (σ : V → Bool) : ℝ :=
  ∑ i, ∑ γ ∈ Walks.pfrom G (x i),
    |SCBatches.rowCoef G d sl P lam c0 K R0 W O (a i) (x i) γ σ| *
      |SCCutsPre.flipDiff (SCProb.hcMu G lam) (SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i))
        (γ.getLastD (x i)) σ|

end graph

/-- An occurrence (overlap.md:103, :119): unreduced walk `wk` (length `n₀ = |wk| − 1`), `jj`
canceled pairs, reduced simple path `rd`, averaging probability `pr`, test list, contribution `e`. -/
structure Occ (V : Type) (d : ℕ) where
  wk : List V
  jj : ℕ
  rd : List V
  pr : ℝ
  tl : List (Tst V d)
  e : (V → Bool) → ℝ

/-! ## Frozen statements -/

/-- **[D1]** overlap.md:9–15 (D1): both inequalities, for the routes avoiding `O` after the start and
the real leaves of a tested cut, `l ≤ C_s(r+1)`, `r = r_x`. -/
def D1Stmt (d : ℕ) : Prop :=
  ∀ (δ Cs : ℝ) (Kb Ccut : ℕ), 0 < δ → 0 ≤ Cs → ∃ c2 C : ℝ, 0 < c2 ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (Gm : SimpleGraph V) (a x : V)
        (pre : Option V) (n : ℕ) (Vi : ℝ) (T : SCCutsPre.Cut V d), (∀ z, 0 ≤ W z) →
        TRow G d Kb Ccut δ O W Gm a x pre n Vi T →
        (∀ lf ∈ T.P, ∑ l ∈ range (⌊Cs * ((SCCutsPre.rx G d W x : ℝ) + 1)⌋₊ + 1), spW G d O x (T.lab lf) l ≤
          C * (d : ℝ) ^ (-(c2 * (SCCutsPre.rx G d W x : ℝ)))) ∧
        ∑ lf ∈ T.P, ((d : ℝ)⁻¹) ^ lf.length *
            ∑ l ∈ range (⌊Cs * ((SCCutsPre.rx G d W x : ℝ) + 1)⌋₊ + 1), spW G d O x (T.lab lf) l ≤
          C * SCCutsPre.Vc G d W x

/-- **[D2]** overlap.md:25–40 (D2), one scale `s`, weights with `max_v Σ_{v_j=v} w_j ≤ C_w d^{-ωs}`;
`ε, ξ` depend only on the exponents. -/
def D2Stmt (d : ℕ) : Prop :=
  ∀ (c3 C3 Cbias ω : ℝ) (Kt : ℕ), 0 < c3 → 0 ≤ Cbias → 0 < ω → 1 ≤ Kt →
    ∃ ε ξ : ℝ, 0 < ε ∧ 0 < ξ ∧ ∀ Cw L : ℝ, 0 ≤ Cw → 0 ≤ L → ∃ CL : ℝ, 0 ≤ CL ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, SCPositive.IsSubcrit d lam →
        ∀ (τ : Type) [Fintype τ] (tst : τ → Tst V d) (w : τ → ℝ) (S : Finset τ) (s : ℕ),
          (∀ t ∈ S, (tst t).sc = s ∧ TstOK G d lam c3 C3 Cbias Kt (tst t)) → (∀ t, 0 ≤ w t) →
          (∀ v : V, ∑ t ∈ S.filter (fun t => (tst t).hd = v), w t ≤ Cw * (d : ℝ) ^ (-(ω * s))) →
            SCPositive.logMGF (SCProb.hcMu G lam) (fun σ => L * (d : ℝ) ^ (ε * (s : ℝ)) *
                ∑ t ∈ S, w t * tfail (SCProb.hcMu G lam) (tst t) σ) ≤
              CL * (d : ℝ) ^ (-(ξ * s)) * ∑ t ∈ S, w t

/-- **[CUT]** overlap.md §3.1 ((D3), the rough bound, the excluded family, the test bias), on a
family of tested rows: sensitivities `Ls` with `Γ_{iz} ≤ Σ_{lab = z} Ls`; tested bound off `Exc`;
test lists rooted on the leaf routes; excluded mass; the counts that (D7) uses. -/
def CutSideStmt (d : ℕ) : Prop :=
  ∀ (lamLo Cb δ : ℝ) (Kb Ccut : ℕ), 0 < lamLo → 0 ≤ Cb → 0 < δ → 1 ≤ Kb →
  ∀ κ : ℝ, 0 < κ → ∃ (c3 C3 Cbias : ℝ) (Kt : ℕ), 0 < c3 ∧ 0 ≤ Cbias ∧ 1 ≤ Kt ∧
  ∀ (ζ ε : ℝ) (mult : ℕ), 0 < ζ → 0 < ε → ∃ (C : ℝ) (Cp : ℕ), 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (Gm : SimpleGraph V)
    (ι : Type) [Fintype ι] [DecidableEq ι] (a x : ι → V) (pre : ι → Option V) (n : ι → ℕ)
    (Vi : ι → ℝ) (T : ι → SCCutsPre.Cut V d),
    (∀ i, SCBatches.RowOK G d lamLo Cb lam O W (a i) (x i)) →
    (∀ z, (univ.filter (fun i => x i = z)).card ≤ mult) →
    (∀ i, TRow G d Kb Ccut δ O W Gm (a i) (x i) (pre i) (n i) (Vi i) (T i)) →
    (∀ i b, pre i = some b → lam b = 0) → (∀ i, pre i = none → O = ∅) →
    ∃ (Ls : ι → List (Fin (d + 1)) → (V → Bool) → ℝ) (Exc : ι → Finset (List (Fin (d + 1))))
      (tl : ι → List (Fin (d + 1)) → List (Tst V d)),
      (∀ i, Exc i ⊆ (T i).P) ∧
      (∀ i (σ : V → Bool), 0 < SCProb.hcMu G lam σ → ∀ z : V,
        |SCCutsPre.flipDiff (SCProb.hcMu G lam) (SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i)) z σ| ≤
          ∑ lf ∈ (T i).P.filter (fun lf => (T i).lab lf = z), Ls i lf σ) ∧
      (∀ i lf (σ : V → Bool), 0 < SCProb.hcMu G lam σ → 0 ≤ Ls i lf σ ∧
        Ls i lf σ ≤ C * (d : ℝ) ^ (-(1 - ζ) * (lf.length : ℝ))) ∧
      (∀ i, ∀ lf ∈ (T i).P \ Exc i, ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        Ls i lf σ ≤ C * ((d : ℝ)⁻¹) ^ lf.length * bfac ε (SCProb.hcMu G lam) (tl i lf) σ) ∧
      (∀ i, ∀ lf ∈ (T i).P \ Exc i, ∀ t ∈ tl i lf,
        TstOK G d lam c3 C3 Cbias Kt t ∧ t.sc ≤ lf.length) ∧
      (∀ i lf (s : ℕ), ((tl i lf).filter (fun t => t.sc = s)).length ≤ Cp) ∧
      (∀ i, ∑ lf ∈ Exc i, ((d : ℝ)⁻¹) ^ lf.length ≤
        C * (1 + (SCCutsPre.rx G d W (x i) : ℝ)) ^ Cp * (d : ℝ) ^ (7 * κ * (SCCutsPre.rx G d W (x i) : ℝ)) *
          SCCutsPre.Vc G d W (x i)) ∧
      (∀ (v : V) (s r : ℕ),
        ∑ i ∈ univ.filter (fun i => SCCutsPre.rx G d W (x i) = r),
          ∑ lf ∈ ((T i).P \ Exc i).filter (fun lf => ∃ t ∈ tl i lf, t.sc = s ∧ t.hd = v),
            ((d : ℝ)⁻¹) ^ lf.length ≤ C * (1 + (r : ℝ)) ^ Cp) ∧
      (∀ i (z : V), ∑ lf ∈ (T i).P.filter (fun lf => (T i).lab lf = z), ((d : ℝ)⁻¹) ^ lf.length ≤
        C * (d : ℝ) ^ (-((SCCutsPre.rx G d W (x i) : ℝ) / 2)))

/-- The coefficient certificate (overlap.md §§3.2–3.3, (D4)–(D6), and the insertion and reversal
counts of §4) for the coefficients `rowCoef P`, in the constant order of the batches. -/
def CoefCertFor (d : ℕ) (lamLo : ℝ) (P : SCBatches.HBProv d) : Prop :=
  ∀ (Kth Cb : ℝ) (mult : ℕ), 0 < Kth → 0 ≤ Cb →
  ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s → ∀ K : ℕ, ∃ R0s : ℕ, ∀ R0 : ℕ, R0s ≤ R0 →
  ∃ (Cs c3 C3 Cbias : ℝ) (Kt : ℕ), 0 ≤ Cs ∧ 0 < c3 ∧ 0 ≤ Cbias ∧ 1 ≤ Kt ∧
  ∀ ε0 ζ ε : ℝ, 0 < ε0 → 0 < ζ → 0 < ε → ε ≤ ε0 → ∃ (C : ℝ) (Cp : ℕ), 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (Pth : List V) (lam : V → ℝ)
    (O : Finset V) (W : V → ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (a x : ι → V),
    SCBatches.BatSet G d lamLo Cb lam O W (SCTransport.setA G Pth) mult a x →
    (∀ i, x i ∉ SCTransport.Hset G d Kth (1 / (SCBatches.Rsc G d c0 W (x i) : ℝ))
      (SCTransport.setA G Pth)) →
    ∃ (N : ℕ) (oc : Fin N → Occ V d) (rw : Fin N → ι),
      (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ → ∀ i, ∀ γ ∈ Walks.pfrom G (x i),
        |SCBatches.rowCoef G d sl P lam c0 K R0 W O (a i) (x i) γ σ| ≤
          ∑ o ∈ univ.filter (fun o => rw o = i ∧ (oc o).rd = γ), |(oc o).e σ|) ∧
      (∀ o, (oc o).rd ∈ Walks.pfrom G (x (rw o)) ∧ (∀ y ∈ (oc o).rd.tail, y ∉ O) ∧
        (oc o).rd.length + 2 * (oc o).jj = (oc o).wk.length ∧
        ((oc o).wk.length : ℝ) ≤ Cs * ((SCCutsPre.rx G d W (x (rw o)) : ℝ) + 1) ∧ 0 ≤ (oc o).pr) ∧
      (∀ o (σ : V → Bool), 0 < SCProb.hcMu G lam σ → |(oc o).e σ| ≤
        (oc o).pr * C * (d : ℝ) ^ (-(1 - ζ) * (((oc o).wk.length : ℝ) - 1))) ∧
      (∀ o (σ : V → Bool), 0 < SCProb.hcMu G lam σ → |(oc o).e σ| ≤
        (oc o).pr * C * (d : ℝ) ^ (-(((oc o).wk.length : ℝ) - 1) + ε * (oc o).jj) *
          bfac ε (SCProb.hcMu G lam) (oc o).tl σ) ∧
      (∀ o, ∀ t ∈ (oc o).tl, TstOK G d lam c3 C3 Cbias Kt t ∧
        (t.sc : ℝ) ≤ Cs * ((SCCutsPre.rx G d W (x (rw o)) : ℝ) + 1)) ∧
      (∀ o (s : ℕ), ((((oc o).tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤
        C * (1 + (s : ℝ)) ^ Cp) ∧
      (∀ i (γ : List V), ∑ o ∈ univ.filter (fun o => rw o = i ∧ (oc o).rd = γ),
        (oc o).pr * (d : ℝ) ^ (-(((oc o).wk.length : ℝ) - 1) + ε0 * (oc o).jj) ≤
          C * ((d : ℝ)⁻¹) ^ (γ.length - 1)) ∧
      (∀ (v : V) (s r : ℕ), ∑ o ∈ univ.filter (fun o => SCCutsPre.rx G d W (x (rw o)) = r ∧
          ∃ t ∈ (oc o).tl, t.sc = s ∧ t.hd = v),
        (oc o).pr * (d : ℝ) ^ (-(((oc o).wk.length : ℝ) - 1) + ε0 * (oc o).jj) ≤
          C * (1 + (r : ℝ)) ^ Cp * (d : ℝ) ^ (ε0 * Cs * ((r : ℝ) + 1)))

/-- **[COEF]** overlap.md §§3.2–3.3: the weak return construction of (H9) is a valid (H1) provider
(overlap.md:79) whose batches coefficients have the certificate `CoefCertFor`. -/
def CoefStmt (d : ℕ) : Prop :=
  ∀ lamLo : ℝ, 0 < lamLo → ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 < b → b ≤ ρ → ∃ CH : ℝ, 0 ≤ CH ∧
    ∃ P : SCBatches.HBProv d, SCBatches.HBValid d lamLo b CH P ∧ CoefCertFor d lamLo P

/-- The domination of the (P13) functional by weighted failed tests (overlap.md:121–123, the output
of §4 before (D2)): admissible tests, per-scale totals `≤ C(1+s)^C ΣV`, per-root weights
`≤ C_w d^{-ωs}`, and `X ≤ CΣV + CΣ_t w_t d^{εs_t}B(F_t)` on the support. -/
def DomFor (d : ℕ) (lamLo : ℝ) (P : SCBatches.HBProv d) : Prop :=
  ∀ (Kth Cb δ : ℝ) (mult Kb Ccut : ℕ), 0 < Kth → 0 ≤ Cb → 0 < δ → 1 ≤ Kb →
  ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s → ∀ K : ℕ, ∃ R0s : ℕ, ∀ R0 : ℕ, R0s ≤ R0 →
  ∃ (c3 C3 Cbias ω : ℝ) (Kt : ℕ), 0 < c3 ∧ 0 ≤ Cbias ∧ 0 < ω ∧ 1 ≤ Kt ∧
  ∀ ε : ℝ, 0 < ε → ∃ (C Cw : ℝ) (Cp : ℕ), 0 ≤ C ∧ 0 ≤ Cw ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (Pth : List V) (lam : V → ℝ)
    (O : Finset V) (W : V → ℝ) (Gm : SimpleGraph V) (ι : Type) [Fintype ι] [DecidableEq ι]
    (a x : ι → V) (pre : ι → Option V) (n : ι → ℕ) (Vi : ι → ℝ) (T : ι → SCCutsPre.Cut V d),
    SCBatches.BatSet G d lamLo Cb lam O W (SCTransport.setA G Pth) mult a x →
    (∀ i, x i ∉ SCTransport.Hset G d Kth (1 / (SCBatches.Rsc G d c0 W (x i) : ℝ))
      (SCTransport.setA G Pth)) →
    (∀ i, TRow G d Kb Ccut δ O W Gm (a i) (x i) (pre i) (n i) (Vi i) (T i)) →
    (∀ i b, pre i = some b → lam b = 0) → (∀ i, pre i = none → O = ∅) →
    ∃ (N : ℕ) (tst : Fin N → Tst V d) (wt : Fin N → ℝ),
      0 ≤ ∑ i, SCCutsPre.Vc G d W (x i) ∧ (∀ t, 0 ≤ wt t) ∧
      (∀ t, TstOK G d lam c3 C3 Cbias Kt (tst t)) ∧
      (∀ s : ℕ, ∑ t ∈ univ.filter (fun t => (tst t).sc = s), wt t ≤
        C * (1 + (s : ℝ)) ^ Cp * ∑ i, SCCutsPre.Vc G d W (x i)) ∧
      (∀ (s : ℕ) (v : V), ∑ t ∈ (univ.filter (fun t => (tst t).sc = s)).filter
          (fun t => (tst t).hd = v), wt t ≤ Cw * (d : ℝ) ^ (-(ω * s))) ∧
      (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        Xsum G d sl P lam c0 K R0 W O a x T σ ≤ C * ∑ i, SCCutsPre.Vc G d W (x i) +
          C * ∑ t, wt t * (d : ℝ) ^ (ε * ((tst t).sc : ℝ)) * tfail (SCProb.hcMu G lam) (tst t) σ)

/-- **[D7]** overlap.md §4 (D7): the pair weights `d^{-k-n₀+ε₀j}` turn the two certificates into the
domination `DomFor` (with [D1] and [CUT] as inputs of the node). -/
def D7Stmt (d : ℕ) : Prop :=
  ∀ (lamLo : ℝ) (P : SCBatches.HBProv d), 0 < lamLo → CoefCertFor d lamLo P → DomFor d lamLo P

/-- (P13) for the coefficients `rowCoef P` (cuts.md:126), on tested rows of either law:
`log E exp(cΣ_{i,γ}|c_{iγ}|Γ_{i,z(γ)}) ≤ CΣ_iV(x_i)` (overlap.md:125 "bounded by `CΣ_AV`"). -/
def P13For (d : ℕ) (lamLo : ℝ) (P : SCBatches.HBProv d) : Prop :=
  ∀ (Kth Cb δ : ℝ) (mult Kb Ccut : ℕ), 0 < Kth → 0 ≤ Cb → 0 < δ → 1 ≤ Kb →
  ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s → ∀ K : ℕ, ∃ R0s : ℕ, ∀ R0 : ℕ, R0s ≤ R0 →
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (Pth : List V) (lam : V → ℝ)
    (O : Finset V) (W : V → ℝ) (Gm : SimpleGraph V) (ι : Type) [Fintype ι] [DecidableEq ι]
    (a x : ι → V) (pre : ι → Option V) (n : ι → ℕ) (Vi : ι → ℝ) (T : ι → SCCutsPre.Cut V d),
    SCBatches.BatSet G d lamLo Cb lam O W (SCTransport.setA G Pth) mult a x →
    (∀ i, x i ∉ SCTransport.Hset G d Kth (1 / (SCBatches.Rsc G d c0 W (x i) : ℝ))
      (SCTransport.setA G Pth)) →
    (∀ i, TRow G d Kb Ccut δ O W Gm (a i) (x i) (pre i) (n i) (Vi i) (T i)) →
    (∀ i b, pre i = some b → lam b = 0) → (∀ i, pre i = none → O = ∅) →
      SCPositive.logMGF (SCProb.hcMu G lam) (fun σ => c * Xsum G d sl P lam c0 K R0 W O a x T σ) ≤
        C * ∑ i, SCCutsPre.Vc G d W (x i)

/-- **(P13) (target)** cuts.md:126 for "the particular coefficients in [batches]" (overlap.md:3): a
valid (H1) provider (overlap.md:79, the weak return construction) at every `b ∈ (2, ρ]` whose
coefficients `rowCoef P` satisfy (P13). CUTS-UL applies SC-BATCHES' (P12) at the same `P`. -/
def P13OvStmt (d : ℕ) : Prop :=
  ∀ lamLo : ℝ, 0 < lamLo → ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 < b → b ≤ ρ → ∃ CH : ℝ, 0 ≤ CH ∧
    ∃ P : SCBatches.HBProv d, SCBatches.HBValid d lamLo b CH P ∧ P13For d lamLo P

/-! ## Sub-split of `[CUT]` (`CutSideStmt`; report §12, overlap.md §3.1) -/

section cutSplit

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Forward sub-cut of `T` rooted at `v` (for `v ∈ T.S`, `v ≠ []`, excluding `v.dropLast`;
overlap.md:66). -/
def cutBranch (T : SCCutsPre.Cut V d) (v : List (Fin (d + 1))) : SCCutsPre.Cut V d where
  S := (T.S.filter (fun γ => v <+: γ)).image (fun γ => γ.drop v.length)
  P := (T.P.filter (fun γ => v <+: γ)).image (fun γ => γ.drop v.length)
  lab := fun γ => T.lab (v ++ γ)

/-- Test list `𝒯_γ` along a leaf route of a balanced cut (overlap.md:66, C-3 §4 (D3)): at every
noninitial interior prefix `u = lf.take j` (`1 ≤ j`, remaining length `s = |lf| - j ≥ 2*Kb`), all
forward children `u ++ [c] ∈ T.S` at scale `s`. -/
def cutTstList (Kb : ℕ) (T : SCCutsPre.Cut V d) (lf : List (Fin (d + 1))) : List (Tst V d) :=
  (List.range lf.length).flatMap fun j =>
    if 1 ≤ j ∧ 2 * Kb ≤ lf.length - j then
      let u := lf.take j
      (List.finRange (d + 1)).filterMap fun c =>
        if u ++ [c] ∈ T.S then
          some ⟨T.lab u, T.lab (u ++ [c]), cutBranch T (u ++ [c]), lf.length - j⟩
        else none
    else []

/-- Bad-leaf predicate of overlap.md:63–64: in `(P2)` (`pre = none`), some noninitial interior site
has `V > d^{-κr}`; in `(P3)` (`pre = some _`), some noninitial interior dart has
`b^+(⌈d^{κr}⌉ + 10) > d^{-κr}`. -/
def cutBadLeaf (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (O : Finset V) (W : V → ℝ)
    (κ : ℝ) (pre : Option V) (x : V) (T : SCCutsPre.Cut V d) (lf : List (Fin (d + 1))) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ j < lf.length ∧
    match pre with
    | none => (d : ℝ) ^ (-(κ * (SCCutsPre.rx G d W x : ℝ))) <
        SCCutsPre.Vc G d W (T.lab (lf.take j))
    | some _ => (d : ℝ) ^ (-(κ * (SCCutsPre.rx G d W x : ℝ))) <
        SCCutsPre.bDart G d O (T.lab (lf.take (j - 1))) (T.lab (lf.take j))
          (⌈(d : ℝ) ^ (κ * (SCCutsPre.rx G d W x : ℝ))⌉₊ + 10)

open Classical in
/-- Excluded leaf family `Exc` of (D3) (overlap.md:63–64). -/
def cutExc (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (O : Finset V) (W : V → ℝ)
    (κ : ℝ) (pre : Option V) (x : V) (T : SCCutsPre.Cut V d) : Finset (List (Fin (d + 1))) :=
  T.P.filter (fun lf => cutBadLeaf G d O W κ pre x T lf)

open Classical in
/-- Bare truncated RP sensitivity of a leaf `lf` (heat.md (H12), overlap.md §3.1): zero off `T.P`
or when `lam x = 0`, else `truncRoute (msgW … σ) C₀ lf` plus `1` at depth-1 leaves (covering the
`(P2)` boundary-predecessor case `a ∈ bdry T`). -/
def cutRpW (lam : V → ℝ) (x : V) (T : SCCutsPre.Cut V d) (C₀ : ℕ) (lf : List (Fin (d + 1)))
    (σ : V → Bool) : ℝ :=
  if lam x = 0 ∨ lf ∉ T.P then 0 else
    SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab (fun γ => lam (T.lab γ)) σ) C₀ lf +
      (if lf.length = 1 then 1 else 0)

end cutSplit

/-- **[CUT-RP]** (`N.cut_rp`, overlap.md:52–59, heat.md (H12)/(H13)): RP sensitivity decomposition
of `flipDiff` on a single tested cut and the rough bound `cutRpW ≤ C d^{-(1-ζ)|lf|}`. -/
def CutRpStmt (d : ℕ) : Prop :=
  ∀ (lamLo : ℝ) (Kb : ℕ), 0 < lamLo → 1 ≤ Kb →
  ∃ (C₀ : ℕ) (Crp : ℝ), 0 ≤ Crp ∧
  ∀ (ζ : ℝ), 0 < ζ → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (a x : V) (pre : Option V)
    (T : SCCutsPre.Cut V d),
    SCCutsPre.LamOK d lamLo lam → (∀ v, v ∉ O → lam v = lamc d) → G.Adj a x →
    SCCutsPre.IsCut G d x pre T → SCCutsPre.IsBal d pre Kb T →
    (pre = none ∨ pre = some a) → (∀ γ ∈ T.S, γ ≠ [] → T.lab γ ∉ O) →
    (∀ b, pre = some b → lam b = 0) → (pre = none → O = ∅) →
    (∀ (σ : V → Bool), 0 < SCProb.hcMu G lam σ → ∀ z : V,
      |SCCutsPre.flipDiff (SCProb.hcMu G lam) (SCCutsPre.Mrow (SCProb.hcMu G lam) a x T) z σ| ≤
        ∑ lf ∈ T.P.filter (fun lf => T.lab lf = z), Crp * cutRpW lam x T C₀ lf σ) ∧
    (∀ lf (σ : V → Bool), 0 < SCProb.hcMu G lam σ →
      0 ≤ cutRpW lam x T C₀ lf σ ∧
      cutRpW lam x T C₀ lf σ ≤ C * (d : ℝ) ^ (-(1 - ζ) * (lf.length : ℝ)))

/-- **[CUT-D3]** (`N.cut_d3`, overlap.md:66–67, C-3 Lemma F + Lemma C): tested bound
`cutRpW ≤ C d^{-|lf|} 𝓑_ε(cutTstList)` for every real leaf of a balanced cut. -/
def CutD3Stmt (d : ℕ) : Prop :=
  ∀ (lamLo : ℝ) (Kb C₀ : ℕ) (ε : ℝ), 0 < lamLo → 1 ≤ Kb → 0 < ε →
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (a x : V) (pre : Option V)
    (T : SCCutsPre.Cut V d),
    SCCutsPre.LamOK d lamLo lam → (∀ v, v ∉ O → lam v = lamc d) → G.Adj a x →
    SCCutsPre.IsCut G d x pre T → SCCutsPre.IsBal d pre Kb T →
    (pre = none ∨ pre = some a) → (∀ γ ∈ T.S, γ ≠ [] → T.lab γ ∉ O) →
    (∀ b, pre = some b → lam b = 0) → (pre = none → O = ∅) →
    ∀ lf ∈ T.P, ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
      cutRpW lam x T C₀ lf σ ≤
        C * ((d : ℝ)⁻¹) ^ lf.length * bfac ε (SCProb.hcMu G lam) (cutTstList Kb T lf) σ

/-- **[CUT-EXC]** (`N.cut_exc`, overlap.md:60–64, C-3 §5.3): excluded-leaf bare mass
`Σ_{lf ∈ cutExc} d^{-|lf|} ≤ C (1 + r)^Cp d^{7κr} V(x)` via (P4) and (P6). -/
def CutExcStmt (d : ℕ) : Prop :=
  ∀ (lamLo Cb δ : ℝ) (Kb Ccut : ℕ), 0 < lamLo → 0 ≤ Cb → 0 < δ → 1 ≤ Kb →
  ∀ κ : ℝ, 0 < κ → ∃ (C : ℝ) (Cp : ℕ), 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (Gm : SimpleGraph V)
    (a x : V) (pre : Option V) (n : ℕ) (Vi : ℝ) (T : SCCutsPre.Cut V d),
    SCBatches.RowOK G d lamLo Cb lam O W a x →
    TRow G d Kb Ccut δ O W Gm a x pre n Vi T →
    (∀ b, pre = some b → lam b = 0) → (pre = none → O = ∅) →
      ∑ lf ∈ cutExc G d O W κ pre x T, ((d : ℝ)⁻¹) ^ lf.length ≤
        C * (1 + (SCCutsPre.rx G d W x : ℝ)) ^ Cp *
          (d : ℝ) ^ (7 * κ * (SCCutsPre.rx G d W x : ℝ)) * SCCutsPre.Vc G d W x

/-- **[CUT-BIAS]** (`N.cut_bias`, overlap.md:63–66, C-3 §5.2): every test in `cutTstList` on a
non-excluded leaf is admissible (`TstOK`) and has scale `≤ |lf|`, via (P4), (P6), (P7). -/
def CutBiasStmt (d : ℕ) : Prop :=
  ∀ (lamLo Cb δ : ℝ) (Kb Ccut : ℕ), 0 < lamLo → 0 ≤ Cb → 0 < δ → 1 ≤ Kb →
  ∀ κ : ℝ, 0 < κ → ∃ (c3 C3 Cbias : ℝ) (Kt : ℕ), 0 < c3 ∧ 0 ≤ Cbias ∧ 1 ≤ Kt ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (Gm : SimpleGraph V)
    (a x : V) (pre : Option V) (n : ℕ) (Vi : ℝ) (T : SCCutsPre.Cut V d),
    SCBatches.RowOK G d lamLo Cb lam O W a x →
    TRow G d Kb Ccut δ O W Gm a x pre n Vi T →
    (∀ b, pre = some b → lam b = 0) → (pre = none → O = ∅) →
    ∀ lf ∈ T.P \ cutExc G d O W κ pre x T, ∀ t ∈ cutTstList Kb T lf,
      TstOK G d lam c3 C3 Cbias Kt t ∧ t.sc ≤ lf.length

/-- **[CUT-COUNT]** (`N.cut_count`, overlap.md:66, :121–123): per-scale test count, cut-side
reversal count, and per-label leaf mass `≤ C d^{-r/2}` (purely combinatorial on `TRow`). -/
def CutCountStmt (d : ℕ) : Prop :=
  ∀ (δ : ℝ) (Kb Ccut mult : ℕ), 0 < δ → 1 ≤ Kb →
  ∃ (C : ℝ) (Cp : ℕ), 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (O : Finset V) (W : V → ℝ) (Gm : SimpleGraph V)
    (ι : Type) [Fintype ι] [DecidableEq ι] (a x : ι → V) (pre : ι → Option V) (n : ι → ℕ)
    (Vi : ι → ℝ) (T : ι → SCCutsPre.Cut V d),
    (∀ z, 0 ≤ W z) →
    (∀ z, (univ.filter (fun i => x i = z)).card ≤ mult) →
    (∀ i, TRow G d Kb Ccut δ O W Gm (a i) (x i) (pre i) (n i) (Vi i) (T i)) →
    (∀ i lf (s : ℕ), ((cutTstList Kb (T i) lf).filter (fun t => t.sc = s)).length ≤ Cp) ∧
    (∀ (v : V) (s r : ℕ),
      ∑ i ∈ univ.filter (fun i => SCCutsPre.rx G d W (x i) = r),
        ∑ lf ∈ (T i).P.filter (fun lf => ∃ t ∈ cutTstList Kb (T i) lf, t.sc = s ∧ t.hd = v),
          ((d : ℝ)⁻¹) ^ lf.length ≤ C * (1 + (r : ℝ)) ^ Cp) ∧
    (∀ i (z : V), ∑ lf ∈ (T i).P.filter (fun lf => (T i).lab lf = z), ((d : ℝ)⁻¹) ^ lf.length ≤
      C * (d : ℝ) ^ (-((SCCutsPre.rx G d W (x i) : ℝ) / 2)))

/-! ## Sub-split of `[COEF]` (`CoefStmt`; report §12, overlap.md §§3.2–3.3, 4) -/

section coefSplit

/-- Length of the longest common prefix of two vertex lists. -/
def commonPrefixLen {V : Type*} [DecidableEq V] : List V → List V → ℕ
  | a :: xs, b :: ys => if a = b then 1 + commonPrefixLen xs ys else 0
  | _, _ => 0

/-- Number of canceled immediate reversals at the joint of a prefix `u` (ending at `r`) and an
interior tree path `γ_in` (starting at `r`; overlap.md:74, :119). -/
def jointCancel {V : Type*} [DecidableEq V] (u γ_in : List V) : ℕ :=
  commonPrefixLen u.reverse γ_in - 1

/-- The (H2) shell-bound expression of `SCHeat.heat_H2R` / C-3 Lemma B. -/
def h2ShellBound (d h₀ : ℕ) (C K : ℝ) (S : Finset (SCBatches.Wd d)) (lam : SCBatches.Wd d → ℝ)
    (l : ℕ) (β : Finset (SCBatches.Wd d)) (s : SCBatches.Wd d) : ℝ :=
  C * ((d : ℝ)⁻¹) ^ l * ∑ t ∈ range (l - h₀ + 1), SCHeat.epsH d C h₀ (l - t) *
    Real.exp (K * ∑ t' ∈ range t, SCHeat.thetaB d S lam l β (s.take t') +
      K * ∑ t' ∈ Ioo t l, SCHeat.thetaInf d S lam l (s.take t'))

/-- The (H2) rough-bound expression of `SCHeat.heat_H2R` / C-3 Corollary R. -/
def h2RoughBound (d : ℕ) (C K : ℝ) (S : Finset (SCBatches.Wd d)) (lam : SCBatches.Wd d → ℝ)
    (l : ℕ) (s : SCBatches.Wd d) : ℝ :=
  C * ((d : ℝ)⁻¹) ^ l * Real.exp (K * ∑ t ∈ range l, SCHeat.thetaInf d S lam l (s.take t))

/-- The pointwise weak-descent bound expression of `SCHeat.weak_pt` / C-3 Lemma E. -/
def weakPtBound (d : ℕ) (K ε : ℝ) (L : ℕ) (C : ℝ) (S : Finset (SCBatches.Wd d))
    (lam : SCBatches.Wd d → ℝ) (z : SCBatches.Wd d) : ℝ :=
  C * (d : ℝ) ^ (-(1 - ε) * (z.length : ℝ)) *
    Real.exp (K * ∑ t ∈ range (L * (z.length / L)),
      SCHeat.thetaInf d S lam (L * (t / L + 1)) (z.take t))

/-- Abstract (H9) pointwise upper bound for the root weak-return construction (`SCHeat.N.h1_root_c`
using `heat_H2R` and `weak_pt`; overlap.md:79–98, C-3 §4 (D4)). -/
def rootWeakBound (d h₀ : ℕ) (C_h2 K_h2 K_wk ε_wk : ℝ) (L : ℕ) (C_wk : ℝ)
    (S : Finset (SCBatches.Wd d)) (lam : SCBatches.Wd d → ℝ) (I : Finset (SCBatches.Wd d))
    (z : SCBatches.Wd d) : ℝ :=
  (if z ∈ SCHeat.trunc1 S z.length (SCHeat.lev (z.length + 1) I) then
      min (h2ShellBound d h₀ C_h2 K_h2 (SCHeat.trunc1 S z.length (SCHeat.lev (z.length + 1) I))
            lam z.length ((SCHeat.lev z.length I).erase z) z)
          (h2RoughBound d C_h2 K_h2 (SCHeat.trunc1 S z.length (SCHeat.lev (z.length + 1) I))
            lam z.length z)
    else 0) +
  ∑ l ∈ Ico (z.length + 1) (S.sup List.length + 1), ∑ a ∈ range (z.length + 1),
    if z ∈ SCHeat.truncPin S l (SCHeat.lev l I) then
      (lamc d / (1 + lamc d)) ^ (l - a) *
        weakPtBound d K_wk ε_wk L C_wk
          (SCHeat.shiftS (SCHeat.truncPin S l (SCHeat.lev l I)) (z.take a))
          (SCHeat.shiftL lam (z.take a)) (z.drop a) *
        ∑ s ∈ (SCHeat.level (SCHeat.trunc1 S l (SCHeat.lev (l + 1) I)) l).filter
            (fun s => z.take a <+: s),
          min (h2ShellBound d h₀ C_h2 K_h2 (SCHeat.trunc1 S l (SCHeat.lev (l + 1) I))
                lam l (SCHeat.lev l I) s)
              (h2RoughBound d C_h2 K_h2 (SCHeat.trunc1 S l (SCHeat.lev (l + 1) I)) lam l s)
    else 0

/-- An (H1) provider `P` obeys the weak-return tree bound (root + 1-step neighbor shift of
`SCHeat.N.h1_root_c`/`h1_nbr_coef`; overlap.md:79, :98). -/
def WeakRetTreeFor (d : ℕ) (lamLo : ℝ) (h₀ : ℕ) (C_h2 K_h2 K_wk ε_wk : ℝ) (L : ℕ) (C_wk : ℝ)
    (P : SCBatches.HBProv d) : Prop :=
  ∀ (S : Finset (SCBatches.Wd d)) (lam : SCBatches.Wd d → ℝ), SCHeat.HeatTree d lamLo S lam →
    ∀ (a0 : ℝ) (w : Fin (d + 1) → ℝ), |a0| + ∑ i, |w i| ≤ 1 →
      ∀ (I : SCHeat.Cfg S), ∀ z ∈ S,
        |P S lam a0 w z (I.1.erase z)| ≤
          rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk S lam I.1 z +
            match z with
            | [] => 0
            | i :: z' =>
                rootWeakBound d h₀ C_h2 K_h2 K_wk ε_wk L C_wk
                  (SCHeat.shiftS S [i]) (SCHeat.shiftL lam [i])
                  ((I.1.filter (fun γ => [i] <+: γ)).image (fun γ => γ.drop 1)) z'

end coefSplit

/-- **[COEF-PROV]** (`N.coef_prov`, overlap.md:79–87, heat.md (H1)/(H2)/(H9)): weak-return
provider construction from root `SCHeat.heat_H2R` and `SCHeat.weak_pt` via `h1_root_c`/`h1_nbr`. -/
def CoefProvStmt (d : ℕ) : Prop :=
  ∀ lamLo : ℝ, 0 < lamLo → ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 < b → b ≤ ρ →
    ∃ (h₀ : ℕ) (C_h2 K_h2 K_wk : ℝ), 0 ≤ C_h2 ∧ 0 ≤ K_h2 ∧ 0 ≤ K_wk ∧
    ∀ ε_wk : ℝ, 0 < ε_wk → (lamc d / (1 + lamc d)) * (d : ℝ) ^ ε_wk < 1 →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ (CH C_wk : ℝ), 0 ≤ CH ∧ 0 ≤ C_wk ∧
        ∃ P : SCBatches.HBProv d, SCBatches.HBValid d lamLo b CH P ∧
          WeakRetTreeFor d lamLo h₀ C_h2 K_h2 K_wk ε_wk L C_wk P

/-- **[COEF-D5]** (`N.coef_d5`, overlap.md:88–97, C-3 Lemma C/D/Cor T/(D5)): shell bounds
(`h2ShellBound`, `h2RoughBound`) and block defect-sum rate (`C_θ` independent of `L, R`) on live
batch trees, their descendant forward subtrees, and live final balls (including 1-step neighbor
shifts `v0.length ≤ 1`). -/
def CoefD5Stmt (d : ℕ) : Prop :=
  ∀ (lamLo : ℝ), 0 < lamLo → ∃ C_θ : ℝ, 0 ≤ C_θ ∧
  ∀ (Cb : ℝ), 0 ≤ Cb → ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s → ∀ K : ℕ,
  ∀ (h₀ : ℕ) (C_h2 K_h2 : ℝ), 0 ≤ C_h2 → 0 ≤ K_h2 →
  ∃ R0s : ℕ, ∀ R0 : ℕ, R0s ≤ R0 →
  ∃ (Cs c3 C3 Cbias : ℝ) (Kt : ℕ), 0 ≤ Cs ∧ 0 < c3 ∧ 0 ≤ Cbias ∧ 1 ≤ Kt ∧
  ∀ ζ ε : ℝ, 0 < ζ → 0 < ε → ∃ (C : ℝ) (Cp : ℕ), 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (lam : V → ℝ) (O : Finset V)
    (W : V → ℝ) (a₀ x : V), SCBatches.RowOK G d lamLo Cb lam O W a₀ x →
    R0 ≤ SCBatches.Rsc G d c0 W x →
    ∀ θ ∈ SCBatches.parSet c0 K (SCBatches.Rsc G d c0 W x),
    -- (1) live batch trees and their descendant forward subtrees (one shared test list per `γ_in`)
    (∀ k < SCBatches.nBat (SCBatches.Rsc G d c0 W x) θ,
      ∀ u ∈ SCBatches.rtPre G a₀ x (SCBatches.batAt (SCBatches.Rsc G d c0 W x) θ k).start,
      SCBatches.liveAt G d c0 W O (SCBatches.Rsc G d c0 W x) θ a₀ x u k →
      ∀ γ_in ∈ SCBatches.ipath G (SCBatches.bInt G (SCBatches.Rsc G d c0 W x) θ a₀ x u k)
          (SCBatches.vtx x u (SCBatches.batAt (SCBatches.Rsc G d c0 W x) θ k).start),
      ∃ tl : List (Tst V d),
        (∀ t ∈ tl, TstOK G d lam c3 C3 Cbias Kt t ∧
          (t.sc : ℝ) ≤ Cs * ((SCCutsPre.rx G d W x : ℝ) + 1) ∧
          ∃ y ∈ γ_in, y = t.hd ∨ G.Adj y t.hd) ∧
        (∀ s : ℕ, (((tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤ C * (1 + (s : ℝ)) ^ Cp) ∧
        -- (1a) shell & defect bounds on `bInt` (and 1-step shift `v0.length ≤ 1`)
        (∀ (σ : V → Bool), 0 < SCProb.hcMu G lam σ → ∀ v0 : SCBatches.Wd d, v0.length ≤ 1 →
          let R := SCBatches.Rsc G d c0 W x
          let I := SCBatches.bInt G R θ a₀ x u k
          let r := SCBatches.vtx x u (SCBatches.batAt R θ k).start
          let S0 := SCBatches.freeS G d sl lam I r σ
          let lam0 := fun z' => lam (SCBatches.wlab G d sl r z')
          let occ0 := SCBatches.occW G d sl lam I r σ
          let S := SCHeat.shiftS S0 v0
          let lamT := SCHeat.shiftL lam0 v0
          let Iocc := (occ0.filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length)
          let j := jointCancel u γ_in
          ∀ z ∈ S, SCBatches.wlab G d sl r (v0 ++ z) = γ_in.getLastD r →
            (∀ l : ℕ, z.length ≤ l → ∀ a : ℕ, a ≤ z.length →
              ∀ s ∈ (SCHeat.level (SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)) l).filter
                  (fun s => z.take a <+: s),
                h2RoughBound d C_h2 K_h2 (SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)) lamT l s ≤
                  C * (d : ℝ) ^ (-(1 - ζ) * (l : ℝ)) ∧
                h2ShellBound d h₀ C_h2 K_h2 (SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)) lamT l
                    (if l = z.length then (SCHeat.lev l Iocc).erase z else SCHeat.lev l Iocc) s ≤
                  C * (d : ℝ) ^ (-(l : ℝ) + ε * ((j + (l - a) : ℕ) : ℝ)) *
                    bfac ε (SCProb.hcMu G lam) tl σ) ∧
            (∀ L : ℕ, 1 ≤ L → ∀ l : ℕ, z.length < l → ∀ a : ℕ, a ≤ z.length →
              z ∈ SCHeat.truncPin S l (SCHeat.lev l Iocc) →
              ∑ t ∈ range (L * ((z.drop a).length / L)),
                SCHeat.thetaInf d (SCHeat.shiftS (SCHeat.truncPin S l (SCHeat.lev l Iocc))
                  (z.take a)) (SCHeat.shiftL lamT (z.take a)) (L * (t / L + 1))
                  ((z.drop a).take t) ≤
                C_θ * (((z.drop a).length : ℝ) / Real.sqrt L +
                  ((z.drop a).length : ℝ) / Real.sqrt R + 1))) ∧
        -- (1b) same bounds on every `(J11)` descendant forward subtree containing `γ_in`'s endpoint
        (∀ i ∈ Icc 1 (SCBatches.batAt (SCBatches.Rsc G d c0 W x) θ k).len,
          ∀ w ∈ SCBatches.extSet G a₀ x u i,
          let R := SCBatches.Rsc G d c0 W x
          let st := (SCBatches.batAt R θ k).start
          let r_b := SCBatches.vtx x u st
          let I_w := SCBatches.fwdSet G (SCBatches.vtx x w (st + i - 1))
            (SCBatches.vtx x w (st + i)) ((SCBatches.batAt R θ k).dep - i)
          let r_w := SCBatches.vtx x w (st + i)
          γ_in.getLastD r_b ∈ I_w →
          ∀ (σ : V → Bool), 0 < SCProb.hcMu G lam σ →
            let S := SCBatches.freeS G d sl lam I_w r_w σ
            let lamT := fun z' => lam (SCBatches.wlab G d sl r_w z')
            let Iocc := SCBatches.occW G d sl lam I_w r_w σ
            ∀ z ∈ S, SCBatches.wlab G d sl r_w z = γ_in.getLastD r_b →
              (∀ l : ℕ, z.length ≤ l → ∀ a : ℕ, a ≤ z.length →
                ∀ s ∈ (SCHeat.level (SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)) l).filter
                    (fun s => z.take a <+: s),
                  h2RoughBound d C_h2 K_h2 (SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)) lamT l s ≤
                    C * (d : ℝ) ^ (-(1 - ζ) * (l : ℝ)) ∧
                  h2ShellBound d h₀ C_h2 K_h2 (SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)) lamT l
                      (if l = z.length then (SCHeat.lev l Iocc).erase z else SCHeat.lev l Iocc) s ≤
                    C * (d : ℝ) ^ (-(l : ℝ) + ε * ((l - a : ℕ) : ℝ)) *
                      bfac ε (SCProb.hcMu G lam) tl σ) ∧
              (∀ L : ℕ, 1 ≤ L → ∀ l : ℕ, z.length < l → ∀ a : ℕ, a ≤ z.length →
                z ∈ SCHeat.truncPin S l (SCHeat.lev l Iocc) →
                ∑ t ∈ range (L * ((z.drop a).length / L)),
                  SCHeat.thetaInf d (SCHeat.shiftS (SCHeat.truncPin S l (SCHeat.lev l Iocc))
                    (z.take a)) (SCHeat.shiftL lamT (z.take a)) (L * (t / L + 1))
                    ((z.drop a).take t) ≤
                  C_θ * (((z.drop a).length : ℝ) / Real.sqrt L +
                    ((z.drop a).length : ℝ) / Real.sqrt R + 1)))) ∧
    -- (2) live final forward ball
    (∀ u ∈ SCBatches.rtPre G a₀ x (SCBatches.totLen θ),
      SCBatches.okBef G d c0 W O (SCBatches.Rsc G d c0 W x) θ a₀ x u
          (SCBatches.nBat (SCBatches.Rsc G d c0 W x) θ) →
      SCBatches.chkFin G d c0 W O (SCBatches.Rsc G d c0 W x) θ a₀ x u →
      ∀ γ_in ∈ SCBatches.ipath G (SCBatches.finInt G (SCBatches.Rsc G d c0 W x) θ a₀ x u)
          (SCBatches.vtx x u (SCBatches.totLen θ)),
      ∃ tl : List (Tst V d),
        (∀ t ∈ tl, TstOK G d lam c3 C3 Cbias Kt t ∧
          (t.sc : ℝ) ≤ Cs * ((SCCutsPre.rx G d W x : ℝ) + 1) ∧
          ∃ y ∈ γ_in, y = t.hd ∨ G.Adj y t.hd) ∧
        (∀ s : ℕ, (((tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤ C * (1 + (s : ℝ)) ^ Cp) ∧
        (∀ (σ : V → Bool), 0 < SCProb.hcMu G lam σ →
          let R := SCBatches.Rsc G d c0 W x
          let I := SCBatches.finInt G R θ a₀ x u
          let r := SCBatches.vtx x u (SCBatches.totLen θ)
          let S := SCBatches.freeS G d sl lam I r σ
          let lamT := fun z' => lam (SCBatches.wlab G d sl r z')
          let Iocc := SCBatches.occW G d sl lam I r σ
          ∀ z ∈ S, SCBatches.wlab G d sl r z = γ_in.getLastD r →
            (∀ l : ℕ, z.length ≤ l → ∀ a : ℕ, a ≤ z.length →
              ∀ s ∈ (SCHeat.level (SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)) l).filter
                  (fun s => z.take a <+: s),
                h2RoughBound d C_h2 K_h2 (SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)) lamT l s ≤
                  C * (d : ℝ) ^ (-(1 - ζ) * (l : ℝ)) ∧
                h2ShellBound d h₀ C_h2 K_h2 (SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)) lamT l
                    (if l = z.length then (SCHeat.lev l Iocc).erase z else SCHeat.lev l Iocc) s ≤
                  C * (d : ℝ) ^ (-(l : ℝ) + ε * ((l - a : ℕ) : ℝ)) *
                    bfac ε (SCProb.hcMu G lam) tl σ) ∧
            (∀ L : ℕ, 1 ≤ L → ∀ l : ℕ, z.length < l → ∀ a : ℕ, a ≤ z.length →
              z ∈ SCHeat.truncPin S l (SCHeat.lev l Iocc) →
              ∑ t ∈ range (L * ((z.drop a).length / L)),
                SCHeat.thetaInf d (SCHeat.shiftS (SCHeat.truncPin S l (SCHeat.lev l Iocc))
                  (z.take a)) (SCHeat.shiftL lamT (z.take a)) (L * (t / L + 1))
                  ((z.drop a).take t) ≤
                C_θ * (((z.drop a).length : ℝ) / Real.sqrt L +
                  ((z.drop a).length : ℝ) / Real.sqrt R + 1))))

/-- The `(D4)` pointwise tree certificate for `SCBatches.hbField … P` (overlap.md §3.2): on every
live batch tree (plus all its descendant `(J11)` subtrees, sharing one test list per `γ_in`) and
every live final forward ball. -/
def D4TreeFor (d : ℕ) (lamLo : ℝ) (P : SCBatches.HBProv d) : Prop :=
  ∀ (Cb : ℝ), 0 ≤ Cb →
  ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s → ∀ K : ℕ, ∃ R0s : ℕ, ∀ R0 : ℕ, R0s ≤ R0 →
  ∃ (Cs c3 C3 Cbias : ℝ) (Kt : ℕ), 0 ≤ Cs ∧ 0 < c3 ∧ 0 ≤ Cbias ∧ 1 ≤ Kt ∧
  ∀ ζ ε : ℝ, 0 < ζ → 0 < ε → ∃ (C : ℝ) (Cp : ℕ), 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (lam : V → ℝ) (O : Finset V)
    (W : V → ℝ) (a₀ x : V), SCBatches.RowOK G d lamLo Cb lam O W a₀ x →
    R0 ≤ SCBatches.Rsc G d c0 W x →
    ∀ θ ∈ SCBatches.parSet c0 K (SCBatches.Rsc G d c0 W x),
    (∀ k < SCBatches.nBat (SCBatches.Rsc G d c0 W x) θ,
      ∀ u ∈ SCBatches.rtPre G a₀ x (SCBatches.batAt (SCBatches.Rsc G d c0 W x) θ k).start,
      SCBatches.liveAt G d c0 W O (SCBatches.Rsc G d c0 W x) θ a₀ x u k →
      ∀ γ_in ∈ SCBatches.ipath G (SCBatches.bInt G (SCBatches.Rsc G d c0 W x) θ a₀ x u k)
          (SCBatches.vtx x u (SCBatches.batAt (SCBatches.Rsc G d c0 W x) θ k).start),
      ∃ tl : List (Tst V d),
        (∀ t ∈ tl, TstOK G d lam c3 C3 Cbias Kt t ∧
          (t.sc : ℝ) ≤ Cs * ((SCCutsPre.rx G d W x : ℝ) + 1) ∧
          ∃ y ∈ γ_in, y = t.hd ∨ G.Adj y t.hd) ∧
        (∀ s : ℕ, (((tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤ C * (1 + (s : ℝ)) ^ Cp) ∧
        (∀ (a0 : ℝ) (wv : V → ℝ),
          let R := SCBatches.Rsc G d c0 W x
          let I := SCBatches.bInt G R θ a₀ x u k
          let r := SCBatches.vtx x u (SCBatches.batAt R θ k).start
          let m := γ_in.length - 1
          let j := jointCancel u γ_in
          (∀ y, wv y ≠ 0 → G.Adj r y) → |a0| + ∑ y, |wv y| ≤ 1 →
          ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
            |SCBatches.hbField G d sl P lam I r a0 wv σ (γ_in.getLastD r)| ≤
              C * (d : ℝ) ^ (-(1 - ζ) * (m : ℝ)) ∧
            |SCBatches.hbField G d sl P lam I r a0 wv σ (γ_in.getLastD r)| ≤
              C * (d : ℝ) ^ (-(m : ℝ) + ε * (j : ℝ)) * bfac ε (SCProb.hcMu G lam) tl σ) ∧
        (∀ i ∈ Icc 1 (SCBatches.batAt (SCBatches.Rsc G d c0 W x) θ k).len,
          ∀ w ∈ SCBatches.extSet G a₀ x u i,
          let R := SCBatches.Rsc G d c0 W x
          let st := (SCBatches.batAt R θ k).start
          let r_b := SCBatches.vtx x u st
          let I_w := SCBatches.fwdSet G (SCBatches.vtx x w (st + i - 1))
            (SCBatches.vtx x w (st + i)) ((SCBatches.batAt R θ k).dep - i)
          let r_w := SCBatches.vtx x w (st + i)
          γ_in.getLastD r_b ∈ I_w →
          ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
            |SCBatches.hbField G d sl P lam I_w r_w 1 (fun _ => 0) σ (γ_in.getLastD r_b)| ≤
              C * (d : ℝ) ^ (-(1 - ζ) * ((γ_in.length - 1 - i : ℕ) : ℝ)) ∧
            |SCBatches.hbField G d sl P lam I_w r_w 1 (fun _ => 0) σ (γ_in.getLastD r_b)| ≤
              C * (d : ℝ) ^ (-((γ_in.length - 1 - i : ℕ) : ℝ)) *
                bfac ε (SCProb.hcMu G lam) tl σ)) ∧
    (∀ u ∈ SCBatches.rtPre G a₀ x (SCBatches.totLen θ),
      SCBatches.okBef G d c0 W O (SCBatches.Rsc G d c0 W x) θ a₀ x u
          (SCBatches.nBat (SCBatches.Rsc G d c0 W x) θ) →
      SCBatches.chkFin G d c0 W O (SCBatches.Rsc G d c0 W x) θ a₀ x u →
      ∀ γ_in ∈ SCBatches.ipath G (SCBatches.finInt G (SCBatches.Rsc G d c0 W x) θ a₀ x u)
          (SCBatches.vtx x u (SCBatches.totLen θ)),
      ∃ tl : List (Tst V d),
        (∀ t ∈ tl, TstOK G d lam c3 C3 Cbias Kt t ∧
          (t.sc : ℝ) ≤ Cs * ((SCCutsPre.rx G d W x : ℝ) + 1) ∧
          ∃ y ∈ γ_in, y = t.hd ∨ G.Adj y t.hd) ∧
        (∀ s : ℕ, (((tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤ C * (1 + (s : ℝ)) ^ Cp) ∧
        (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
          let R := SCBatches.Rsc G d c0 W x
          let I := SCBatches.finInt G R θ a₀ x u
          let r := SCBatches.vtx x u (SCBatches.totLen θ)
          let m := γ_in.length - 1
          |SCBatches.hbField G d sl P lam I r 1 (fun _ => 0) σ (γ_in.getLastD r)| ≤
            C * (d : ℝ) ^ (-(1 - ζ) * (m : ℝ)) ∧
          |SCBatches.hbField G d sl P lam I r 1 (fun _ => 0) σ (γ_in.getLastD r)| ≤
            C * (d : ℝ) ^ (-(m : ℝ)) * bfac ε (SCProb.hcMu G lam) tl σ))

/-- **[COEF-D4]** (`N.coef_d4`, overlap.md §3.2, C-3 §4 (D4)): choosing the block height `L` once
from `CoefProvStmt` and `CoefD5Stmt`, there exists a valid (H1) provider `P` satisfying
`D4TreeFor d lamLo P`. -/
def D4ProvStmt (d : ℕ) : Prop :=
  ∀ lamLo : ℝ, 0 < lamLo → ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 < b → b ≤ ρ → ∃ CH : ℝ, 0 ≤ CH ∧
    ∃ P : SCBatches.HBProv d, SCBatches.HBValid d lamLo b CH P ∧ D4TreeFor d lamLo P

/-- **[COEF-PREFIX]** (`N.coef_prefix`, overlap.md:107–109, C-3 §4 (D6)): rough and tested bounds
for the prefix multipliers `multB * partP` (shared across prefixes of `w_max` inside a live batch),
the remaining rough tail of `partP`, and `Jm` at the final ball, via (J7)–(J8) and (P4)/(P6)/(P7). -/
def CoefPrefixStmt (d : ℕ) : Prop :=
  ∀ (lamLo Cb : ℝ), 0 < lamLo → 0 ≤ Cb →
  ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s → ∀ K : ℕ, ∃ R0s : ℕ, ∀ R0 : ℕ, R0s ≤ R0 →
  ∃ (Cs c3 C3 Cbias : ℝ) (Kt : ℕ), 0 ≤ Cs ∧ 0 < c3 ∧ 0 ≤ Cbias ∧ 1 ≤ Kt ∧
  ∀ ζ ε : ℝ, 0 < ζ → 0 < ε → ∃ (C : ℝ) (Cp : ℕ), 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (lam : V → ℝ) (O : Finset V) (W : V → ℝ) (a₀ x : V),
    SCBatches.RowOK G d lamLo Cb lam O W a₀ x → R0 ≤ SCBatches.Rsc G d c0 W x →
    ∀ θ ∈ SCBatches.parSet c0 K (SCBatches.Rsc G d c0 W x),
    (∀ k < SCBatches.nBat (SCBatches.Rsc G d c0 W x) θ,
      ∀ u ∈ SCBatches.rtPre G a₀ x (SCBatches.batAt (SCBatches.Rsc G d c0 W x) θ k).start,
      SCBatches.liveAt G d c0 W O (SCBatches.Rsc G d c0 W x) θ a₀ x u k →
      (∀ i_max : ℕ, i_max ≤ (SCBatches.batAt (SCBatches.Rsc G d c0 W x) θ k).len →
        ∀ w_max ∈ SCBatches.extSet G a₀ x u i_max,
        ∃ tl : List (Tst V d),
          (∀ t ∈ tl, TstOK G d lam c3 C3 Cbias Kt t ∧
            (t.sc : ℝ) ≤ Cs * ((SCCutsPre.rx G d W x : ℝ) + 1) ∧
            ∃ y ∈ w_max, y = t.hd ∨ G.Adj y t.hd) ∧
          (∀ s : ℕ, (((tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤ C * (1 + (s : ℝ)) ^ Cp) ∧
          (∀ i : ℕ, i ≤ i_max → ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
            let R := SCBatches.Rsc G d c0 W x
            let st := (SCBatches.batAt R θ k).start
            let w := w_max.take (st + i + 1)
            |SCBatches.multB G d lam R θ a₀ x u k σ *
                SCBatches.partP G d lam R θ a₀ x w st (st + i) σ| ≤
              C * (d : ℝ) ^ (ζ * ((st + i : ℕ) : ℝ)) ∧
            |SCBatches.multB G d lam R θ a₀ x u k σ *
                SCBatches.partP G d lam R θ a₀ x w st (st + i) σ| ≤
              C * bfac ε (SCProb.hcMu G lam) tl σ)) ∧
      (∀ i : ℕ, i ≤ (SCBatches.batAt (SCBatches.Rsc G d c0 W x) θ k).len →
        ∀ u' ∈ SCBatches.extSet G a₀ x u (SCBatches.batAt (SCBatches.Rsc G d c0 W x) θ k).len,
        ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
          let R := SCBatches.Rsc G d c0 W x
          let B := SCBatches.batAt R θ k
          |SCBatches.partP G d lam R θ a₀ x u' (B.start + i) (B.start + B.len) σ| ≤
            C * (d : ℝ) ^ (ζ * ((B.len - i : ℕ) : ℝ)))) ∧
    (∀ u ∈ SCBatches.rtPre G a₀ x (SCBatches.totLen θ),
      SCBatches.okBef G d c0 W O (SCBatches.Rsc G d c0 W x) θ a₀ x u
          (SCBatches.nBat (SCBatches.Rsc G d c0 W x) θ) →
      SCBatches.chkFin G d c0 W O (SCBatches.Rsc G d c0 W x) θ a₀ x u →
      ∃ tl : List (Tst V d),
        (∀ t ∈ tl, TstOK G d lam c3 C3 Cbias Kt t ∧
          (t.sc : ℝ) ≤ Cs * ((SCCutsPre.rx G d W x : ℝ) + 1) ∧
          ∃ y ∈ u, y = t.hd ∨ G.Adj y t.hd) ∧
        (∀ s : ℕ, (((tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤ C * (1 + (s : ℝ)) ^ Cp) ∧
        (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
          let R := SCBatches.Rsc G d c0 W x
          |SCBatches.Jm G d lam R θ a₀ x u K σ| ≤ C * (d : ℝ) ^ (ζ * (SCBatches.totLen θ : ℝ)) ∧
          |SCBatches.Jm G d lam R θ a₀ x u K σ| ≤ C * bfac ε (SCProb.hcMu G lam) tl σ))

/-- Per-occurrence `(D6)` certificate on `fieldBat` and `fieldFin` (output of `N.coef_j11`, input
of `N.coef_occ`; overlap.md §3.3). -/
def CoefFieldCertFor (d : ℕ) (lamLo : ℝ) (P : SCBatches.HBProv d) : Prop :=
  ∀ (Cb : ℝ), 0 ≤ Cb →
  ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s → ∀ K : ℕ, ∃ R0s : ℕ, ∀ R0 : ℕ, R0s ≤ R0 →
  ∃ (Cs c3 C3 Cbias : ℝ) (Kt : ℕ), 0 ≤ Cs ∧ 0 < c3 ∧ 0 ≤ Cbias ∧ 1 ≤ Kt ∧
  ∀ ζ ε : ℝ, 0 < ζ → 0 < ε → ∃ (C : ℝ) (Cp : ℕ), 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (lam : V → ℝ) (O : Finset V)
    (W : V → ℝ) (a₀ x : V), SCBatches.RowOK G d lamLo Cb lam O W a₀ x →
    R0 ≤ SCBatches.Rsc G d c0 W x →
    ∀ θ ∈ SCBatches.parSet c0 K (SCBatches.Rsc G d c0 W x),
    (∀ k < SCBatches.nBat (SCBatches.Rsc G d c0 W x) θ,
      ∀ u ∈ SCBatches.rtPre G a₀ x (SCBatches.batAt (SCBatches.Rsc G d c0 W x) θ k).start,
      SCBatches.liveAt G d c0 W O (SCBatches.Rsc G d c0 W x) θ a₀ x u k →
      ∀ γ_in ∈ SCBatches.ipath G (SCBatches.bInt G (SCBatches.Rsc G d c0 W x) θ a₀ x u k)
          (SCBatches.vtx x u (SCBatches.batAt (SCBatches.Rsc G d c0 W x) θ k).start),
      ∃ tl : List (Tst V d),
        (∀ t ∈ tl, TstOK G d lam c3 C3 Cbias Kt t ∧
          (t.sc : ℝ) ≤ Cs * ((SCCutsPre.rx G d W x : ℝ) + 1) ∧
          ∃ y ∈ u ++ γ_in.tail, y = t.hd ∨ G.Adj y t.hd) ∧
        (∀ s : ℕ, (((tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤ C * (1 + (s : ℝ)) ^ Cp) ∧
        (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
          let R := SCBatches.Rsc G d c0 W x
          let st := (SCBatches.batAt R θ k).start
          let r := SCBatches.vtx x u st
          let n0 := st + (γ_in.length - 1)
          let j := jointCancel u γ_in
          |((d : ℝ)⁻¹) ^ st * SCBatches.fieldBat G d sl P lam R θ a₀ x u k σ (γ_in.getLastD r)| ≤
            C * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) ∧
          |((d : ℝ)⁻¹) ^ st * SCBatches.fieldBat G d sl P lam R θ a₀ x u k σ (γ_in.getLastD r)| ≤
            C * (d : ℝ) ^ (-(n0 : ℝ) + ε * (j : ℝ)) * bfac ε (SCProb.hcMu G lam) tl σ)) ∧
    (∀ u ∈ SCBatches.rtPre G a₀ x (SCBatches.totLen θ),
      SCBatches.okBef G d c0 W O (SCBatches.Rsc G d c0 W x) θ a₀ x u
          (SCBatches.nBat (SCBatches.Rsc G d c0 W x) θ) →
      SCBatches.chkFin G d c0 W O (SCBatches.Rsc G d c0 W x) θ a₀ x u →
      ∀ γ_in ∈ SCBatches.ipath G (SCBatches.finInt G (SCBatches.Rsc G d c0 W x) θ a₀ x u)
          (SCBatches.vtx x u (SCBatches.totLen θ)),
      ∃ tl : List (Tst V d),
        (∀ t ∈ tl, TstOK G d lam c3 C3 Cbias Kt t ∧
          (t.sc : ℝ) ≤ Cs * ((SCCutsPre.rx G d W x : ℝ) + 1) ∧
          ∃ y ∈ u ++ γ_in.tail, y = t.hd ∨ G.Adj y t.hd) ∧
        (∀ s : ℕ, (((tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤ C * (1 + (s : ℝ)) ^ Cp) ∧
        (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
          let R := SCBatches.Rsc G d c0 W x
          let st := SCBatches.totLen θ
          let r := SCBatches.vtx x u st
          let n0 := st + (γ_in.length - 1)
          |((d : ℝ)⁻¹) ^ st * SCBatches.fieldFin G d sl P lam R θ a₀ x u σ (γ_in.getLastD r)| ≤
            C * (d : ℝ) ^ (-(1 - ζ) * (n0 : ℝ)) ∧
          |((d : ℝ)⁻¹) ^ st * SCBatches.fieldFin G d sl P lam R θ a₀ x u σ (γ_in.getLastD r)| ≤
            C * (d : ℝ) ^ (-(n0 : ℝ)) * bfac ε (SCProb.hcMu G lam) tl σ))

/-- **[COEF-J11]** (`N.coef_j11`, overlap.md:111–113): combining `D4TreeFor`, `CoefPrefixStmt`,
and `(J11)` yields `CoefFieldCertFor`. -/
def CoefJ11Stmt (d : ℕ) : Prop :=
  ∀ (lamLo : ℝ) (P : SCBatches.HBProv d), 0 < lamLo → D4TreeFor d lamLo P →
    CoefFieldCertFor d lamLo P

/-- `CoefCertFor` restricted to `ε0 ≤ 1 / 2` (upgraded to all `ε0 > 0` by `coefCertFor_of_half`
in `SCOverlapAsm`). -/
def CoefCertHalfFor (d : ℕ) (lamLo : ℝ) (P : SCBatches.HBProv d) : Prop :=
  ∀ (Kth Cb : ℝ) (mult : ℕ), 0 < Kth → 0 ≤ Cb →
  ∃ c0s : ℝ, 0 < c0s ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ c0s → ∀ K : ℕ, ∃ R0s : ℕ, ∀ R0 : ℕ, R0s ≤ R0 →
  ∃ (Cs c3 C3 Cbias : ℝ) (Kt : ℕ), 0 ≤ Cs ∧ 0 < c3 ∧ 0 ≤ Cbias ∧ 1 ≤ Kt ∧
  ∀ ε0 ζ ε : ℝ, 0 < ε0 → ε0 ≤ 1 / 2 → 0 < ζ → 0 < ε → ε ≤ ε0 → ∃ (C : ℝ) (Cp : ℕ), 0 ≤ C ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (Pth : List V) (lam : V → ℝ)
    (O : Finset V) (W : V → ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (a x : ι → V),
    SCBatches.BatSet G d lamLo Cb lam O W (SCTransport.setA G Pth) mult a x →
    (∀ i, x i ∉ SCTransport.Hset G d Kth (1 / (SCBatches.Rsc G d c0 W (x i) : ℝ))
      (SCTransport.setA G Pth)) →
    ∃ (N : ℕ) (oc : Fin N → Occ V d) (rw : Fin N → ι),
      (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ → ∀ i, ∀ γ ∈ Walks.pfrom G (x i),
        |SCBatches.rowCoef G d sl P lam c0 K R0 W O (a i) (x i) γ σ| ≤
          ∑ o ∈ univ.filter (fun o => rw o = i ∧ (oc o).rd = γ), |(oc o).e σ|) ∧
      (∀ o, (oc o).rd ∈ Walks.pfrom G (x (rw o)) ∧ (∀ y ∈ (oc o).rd.tail, y ∉ O) ∧
        (oc o).rd.length + 2 * (oc o).jj = (oc o).wk.length ∧
        ((oc o).wk.length : ℝ) ≤ Cs * ((SCCutsPre.rx G d W (x (rw o)) : ℝ) + 1) ∧ 0 ≤ (oc o).pr) ∧
      (∀ o (σ : V → Bool), 0 < SCProb.hcMu G lam σ → |(oc o).e σ| ≤
        (oc o).pr * C * (d : ℝ) ^ (-(1 - ζ) * (((oc o).wk.length : ℝ) - 1))) ∧
      (∀ o (σ : V → Bool), 0 < SCProb.hcMu G lam σ → |(oc o).e σ| ≤
        (oc o).pr * C * (d : ℝ) ^ (-(((oc o).wk.length : ℝ) - 1) + ε * (oc o).jj) *
          bfac ε (SCProb.hcMu G lam) (oc o).tl σ) ∧
      (∀ o, ∀ t ∈ (oc o).tl, TstOK G d lam c3 C3 Cbias Kt t ∧
        (t.sc : ℝ) ≤ Cs * ((SCCutsPre.rx G d W (x (rw o)) : ℝ) + 1)) ∧
      (∀ o (s : ℕ), ((((oc o).tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤
        C * (1 + (s : ℝ)) ^ Cp) ∧
      (∀ i (γ : List V), ∑ o ∈ univ.filter (fun o => rw o = i ∧ (oc o).rd = γ),
        (oc o).pr * (d : ℝ) ^ (-(((oc o).wk.length : ℝ) - 1) + ε0 * (oc o).jj) ≤
          C * ((d : ℝ)⁻¹) ^ (γ.length - 1)) ∧
      (∀ (v : V) (s r : ℕ), ∑ o ∈ univ.filter (fun o => SCCutsPre.rx G d W (x (rw o)) = r ∧
          ∃ t ∈ (oc o).tl, t.sc = s ∧ t.hd = v),
        (oc o).pr * (d : ℝ) ^ (-(((oc o).wk.length : ℝ) - 1) + ε0 * (oc o).jj) ≤
          C * (1 + (r : ℝ)) ^ Cp * (d : ℝ) ^ (ε0 * Cs * ((r : ℝ) + 1)))

/-- **[COEF-OCC]** (`N.coef_occ`, overlap.md:119–123): packaging `CoefFieldCertFor` into the
occurrence certificate `CoefCertHalfFor` with insertion and reversal counts (purely combinatorial). -/
def CoefOccStmt (d : ℕ) : Prop :=
  ∀ (lamLo : ℝ) (P : SCBatches.HBProv d), 0 < lamLo → CoefFieldCertFor d lamLo P →
    CoefCertHalfFor d lamLo P

end CritFPTAS.SCOverlap
