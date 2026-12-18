import CriticalCounting.Walks.Cost.HCQP

/-!
# Walks/Cost/HCQPDefs: every explicit bound of the hard-core cost lane is quasipolynomial

For each explicit bound function `D` of `Walks/Cost/HC*.lean` (time bounds and size bounds:
`tSample`, `tLvl`, `tCheck`, `tObj`, `tDel`, `tPar`, …) a lemma `qp_D`: if its arguments are
`QP` (resp. `QPS` for the large integers that enter only through their bit size) functions of an
index, so is `D` of them (`QPS` for the large-integer valued `BMk`, `minorBound`, `solDen`).
Each proof unfolds `D` and applies the closure rules of `HCQP.lean` and the earlier `qp_*`
lemmas (tactic `qp`).  The statements were generated mechanically from the definitions.
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith

theorem QP.tsub {ι : Type*} {Z : ι → ℕ} {f g : ι → ℕ} (hf : QP Z f) : QP Z fun i => f i - g i :=
  QP.mono (fun i => Nat.sub_le _ _) hf

theorem qp_card_fin {ι : Type*} {Z : ι → ℕ} {f : ι → ℕ} (hf : QP Z f) :
    QP Z fun i => Fintype.card (Fin (f i)) := by simpa using hf

theorem qp_sizeN {ι : Type*} {Z : ι → ℕ} {f : ι → ℕ} (hf : QPS Z f) :
    QP Z fun i => sizeN (f i) := hf

theorem qps_J0 {ι : Type*} {Z : ι → ℕ} {d k H : ι → ℕ} (hd : QP Z d) (hk : QP Z k) (hH : QP Z H) :
    QPS Z fun i => Sample.J0 (d i) (k i) (H i) :=
  QPS.mono (fun i => J0_le_pow (d i) (k i) (H i))
    (QPS.mul (QPS.pow (QPS.const 2) hd) (QPS.pow (QPS.of_QP (QP.add hH (QP.const 2))) hk))

macro "qp_pre" : tactic => `(tactic| ((try dsimp only) <;> (try simp only [Fintype.card_fin])))

set_option hygiene false in
macro "qp" : tactic => `(tactic| repeat' (first
  | with_reducible assumption
  | with_reducible apply QP.add
  | with_reducible apply QP.mul
  | with_reducible apply QP.pow
  | with_reducible apply QP.tsub
  | with_reducible apply QP.gszQ
  | with_reducible apply QP.size_qps
  | with_reducible apply QPS.mul
  | with_reducible apply QPS.add
  | with_reducible apply QPS.pow
  | with_reducible apply QPS.fact
  | with_reducible apply qps_J0
  | with_reducible apply qp_card_fin
  | with_reducible apply qp_sizeN
  | with_reducible apply qp_gU
  | with_reducible apply qp_cRun
  | with_reducible apply qp_nDart
  | with_reducible apply qp_tIter
  | with_reducible apply qp_herdCap
  | with_reducible apply qp_tHerd
  | with_reducible apply qp_sMk
  | with_reducible apply qp_tMstep
  | with_reducible apply qp_SMk
  | with_reducible apply qp_BMk
  | with_reducible apply qp_SMk'
  | with_reducible apply qp_tMarkov
  | with_reducible apply qp_tGram
  | with_reducible apply qp_tLowerSqrt
  | with_reducible apply qp_tTerm
  | with_reducible apply qp_capP
  | with_reducible apply qp_tPoly
  | with_reducible apply qp_tEvalF
  | with_reducible apply qp_tTop
  | with_reducible apply qp_SL
  | with_reducible apply qp_tLam
  | with_reducible apply qp_tCompress
  | with_reducible apply qp_tAdv
  | with_reducible apply qp_tStep
  | with_reducible apply qp_tSampleK
  | with_reducible apply qp_tSample
  | with_reducible apply qp_tRootTerm
  | with_reducible apply qp_Sy0
  | with_reducible apply qp_tPort
  | with_reducible apply qp_SyA
  | with_reducible apply qp_tStepR
  | with_reducible apply qp_SR
  | with_reducible apply qp_tDel
  | with_reducible apply qp_tOrdCap
  | with_reducible apply qp_Solve_levelBound
  | with_reducible apply qp_Solve_minorBound
  | with_reducible apply qp_sumSz
  | with_reducible apply qp_solSig
  | with_reducible apply qp_tSolve
  | with_reducible apply qp_solDen
  | with_reducible apply qp_ixC
  | with_reducible apply qp_tKer
  | with_reducible apply qp_cPV
  | with_reducible apply qp_SqP
  | with_reducible apply qp_tPull
  | with_reducible apply qp_sFit
  | with_reducible apply qp_Sb
  | with_reducible apply qp_Sfrac
  | with_reducible apply qp_Scoef
  | with_reducible apply qp_Scb
  | with_reducible apply qp_tCoef
  | with_reducible apply qp_tConstB
  | with_reducible apply qp_S3
  | with_reducible apply qp_T3
  | with_reducible apply qp_Sterm
  | with_reducible apply qp_tCT
  | with_reducible apply qp_SMC
  | with_reducible apply qp_tCE
  | with_reducible apply qp_Srt
  | with_reducible apply qp_tCRT
  | with_reducible apply qp_SRC
  | with_reducible apply qp_tCR
  | with_reducible apply qp_Suk
  | with_reducible apply qp_Su
  | with_reducible apply qp_tUs
  | with_reducible apply qp_tU
  | with_reducible apply qp_SE
  | with_reducible apply qp_tEQ
  | with_reducible apply qp_SAt
  | with_reducible apply qp_SA
  | with_reducible apply qp_SBt
  | with_reducible apply qp_SB
  | with_reducible apply qp_Ssig
  | with_reducible apply qp_tAt
  | with_reducible apply qp_tA
  | with_reducible apply qp_tBt
  | with_reducible apply qp_tB
  | with_reducible apply qp_tObj
  | with_reducible apply qp_SLim
  | with_reducible apply qp_tAcc
  | with_reducible apply qp_SLoss
  | with_reducible apply qp_tLoss
  | with_reducible apply qp_tExAcc
  | with_reducible apply qp_Ncbf
  | with_reducible apply qp_sChkf
  | with_reducible apply qp_Sβf
  | with_reducible apply qp_tCheck
  | with_reducible apply qp_tFE
  | with_reducible apply qp_Spf
  | with_reducible apply qp_tPr
  | with_reducible apply qp_tLvl
  | with_reducible apply qp_s16
  | with_reducible apply qp_SthP
  | with_reducible apply qp_shP
  | with_reducible apply qp_StauP
  | with_reducible apply qp_sbP
  | with_reducible apply qp_SAP
  | with_reducible apply qp_SRP
  | with_reducible apply qp_SzetaP
  | with_reducible apply qp_sJP
  | with_reducible apply qp_sHP
  | with_reducible apply qp_SXP
  | with_reducible apply qp_UP
  | with_reducible apply qp_tPar
  | with_reducible apply qp_tOrd1
  | with_reducible apply qp_tLeast
  | with_reducible apply qp_tAccQ
  | with_reducible exact QP.const _
  | with_reducible exact QPS.const _
  | with_reducible apply QPS.of_QP))

theorem qp_gU {ι : Type*} {Z : ι → ℕ} {nf d : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) :
    QP Z fun i => gU (Fin (nf i)) (d i) := by
  unfold gU; qp_pre; qp

theorem qp_cRun {ι : Type*} {Z : ι → ℕ} {nf d t : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_t : QP Z t) :
    QP Z fun i => cRun (Fin (nf i)) (d i) (t i) := by
  unfold cRun; qp_pre; qp

theorem qp_nDart {ι : Type*} {Z : ι → ℕ} {nf d : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) :
    QP Z fun i => nDart (Fin (nf i)) (d i) := by
  unfold nDart; qp_pre; qp

theorem qp_tIter {ι : Type*} {Z : ι → ℕ} {s S : ι → ℕ}
    (h_s : QP Z s) (h_S : QP Z S) :
    QP Z fun i => tIter (s i) (S i) := by
  unfold tIter; qp_pre; qp

theorem qp_herdCap {ι : Type*} {Z : ι → ℕ} {s M Dw Bw DK BK : ι → ℕ}
    (h_s : QP Z s) (h_M : QP Z M) (h_Dw : QPS Z Dw) (h_Bw : QPS Z Bw) (h_DK : QPS Z DK) (h_BK : QPS Z BK) :
    QP Z fun i => herdCap (s i) (M i) (Dw i) (Bw i) (DK i) (BK i) := by
  unfold herdCap; qp_pre; qp

theorem qp_tHerd {ι : Type*} {Z : ι → ℕ} {s M S : ι → ℕ}
    (h_s : QP Z s) (h_M : QP Z M) (h_S : QP Z S) :
    QP Z fun i => tHerd (s i) (M i) (S i) := by
  unfold tHerd; qp_pre; qp

theorem qp_sMk {ι : Type*} {Z : ι → ℕ} {d D B ℓ : ι → ℕ}
    (h_d : QP Z d) (h_D : QPS Z D) (h_B : QPS Z B) (h_ℓ : QP Z ℓ) :
    QP Z fun i => sMk (d i) (D i) (B i) (ℓ i) := by
  unfold sMk; qp_pre; qp

theorem qp_tMstep {ι : Type*} {Z : ι → ℕ} {nf d ℓ S : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_ℓ : QP Z ℓ) (h_S : QP Z S) :
    QP Z fun i => tMstep (Fin (nf i)) (d i) (ℓ i) (S i) := by
  unfold tMstep; qp_pre; qp

theorem qp_SMk {ι : Type*} {Z : ι → ℕ} {nf d r : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_r : QP Z r) :
    QP Z fun i => SMk (Fin (nf i)) (d i) (r i) := by
  unfold SMk; qp_pre; qp

theorem qp_BMk {ι : Type*} {Z : ι → ℕ} {nf d r : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_r : QP Z r) :
    QPS Z fun i => BMk (Fin (nf i)) (d i) (r i) := by
  unfold BMk; qp_pre; qp

theorem qp_SMk' {ι : Type*} {Z : ι → ℕ} {nf d r : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_r : QP Z r) :
    QP Z fun i => SMk' (Fin (nf i)) (d i) (r i) := by
  unfold SMk'; qp_pre; qp

theorem qp_tMarkov {ι : Type*} {Z : ι → ℕ} {nf d r : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_r : QP Z r) :
    QP Z fun i => tMarkov (Fin (nf i)) (d i) (r i) := by
  unfold tMarkov; qp_pre; qp

theorem qp_tGram {ι : Type*} {Z : ι → ℕ} {nf d s r k zJ : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_s : QP Z s) (h_r : QP Z r) (h_k : QP Z k) (h_zJ : QP Z zJ) :
    QP Z fun i => tGram (Fin (nf i)) (d i) (s i) (r i) (k i) (zJ i) := by
  unfold tGram; qp_pre; qp

theorem qp_tLowerSqrt {ι : Type*} {Z : ι → ℕ} {X : ι → ℕ}
    (h_X : QP Z X) :
    QP Z fun i => tLowerSqrt (X i) := by
  unfold tLowerSqrt; qp_pre; qp

theorem qp_tTerm {ι : Type*} {Z : ι → ℕ} {J S : ι → ℕ}
    (h_J : QP Z J) (h_S : QP Z S) :
    QP Z fun i => tTerm (J i) (S i) := by
  unfold tTerm; qp_pre; qp

theorem qp_capP {ι : Type*} {Z : ι → ℕ} {J m S : ι → ℕ}
    (h_J : QP Z J) (h_m : QP Z m) (h_S : QP Z S) :
    QP Z fun i => capP (J i) (m i) (S i) := by
  unfold capP; qp_pre; qp

theorem qp_tPoly {ι : Type*} {Z : ι → ℕ} {J m S : ι → ℕ}
    (h_J : QP Z J) (h_m : QP Z m) (h_S : QP Z S) :
    QP Z fun i => tPoly (J i) (m i) (S i) := by
  unfold tPoly; qp_pre; qp

theorem qp_tEvalF {ι : Type*} {Z : ι → ℕ} {k Sq St Sl : ι → ℕ}
    (h_k : QP Z k) (h_Sq : QP Z Sq) (h_St : QP Z St) (h_Sl : QP Z Sl) :
    QP Z fun i => tEvalF (k i) (Sq i) (St i) (Sl i) := by
  unfold tEvalF; qp_pre; qp

theorem qp_tTop {ι : Type*} {Z : ι → ℕ} {k D Sy Sth Sl : ι → ℕ}
    (h_k : QP Z k) (h_D : QP Z D) (h_Sy : QP Z Sy) (h_Sth : QP Z Sth) (h_Sl : QP Z Sl) :
    QP Z fun i => tTop (k i) (D i) (Sy i) (Sth i) (Sl i) := by
  unfold tTop; qp_pre; qp

theorem qp_SL {ι : Type*} {Z : ι → ℕ} {d : ι → ℕ}
    (h_d : QP Z d) :
    QP Z fun i => SL (d i) := by
  unfold SL; qp_pre; qp

theorem qp_tLam {ι : Type*} {Z : ι → ℕ} {d : ι → ℕ}
    (h_d : QP Z d) :
    QP Z fun i => tLam (d i) := by
  unfold tLam; qp_pre; qp

theorem qp_tCompress {ι : Type*} {Z : ι → ℕ} {ℓ M D DK BK cK : ι → ℕ}
    (h_ℓ : QP Z ℓ) (h_M : QP Z M) (h_D : QPS Z D) (h_DK : QPS Z DK) (h_BK : QPS Z BK) (h_cK : QP Z cK) :
    QP Z fun i => tCompress (ℓ i) (M i) (D i) (DK i) (BK i) (cK i) := by
  unfold tCompress; qp_pre; qp

theorem qp_tAdv {ι : Type*} {Z : ι → ℕ} {nf d s M : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_s : QP Z s) (h_M : QP Z M) :
    QP Z fun i => tAdv (Fin (nf i)) (d i) (s i) (M i) := by
  unfold tAdv; qp_pre; qp

theorem qp_tStep {ι : Type*} {Z : ι → ℕ} {nf d t k J0 M : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_t : QP Z t) (h_k : QP Z k) (h_J0 : QPS Z J0) (h_M : QP Z M) :
    QP Z fun i => tStep (Fin (nf i)) (d i) (t i) (k i) (J0 i) (M i) := by
  unfold tStep; qp_pre; qp

theorem qp_tSampleK {ι : Type*} {Z : ι → ℕ} {nf d t k J0 M : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_t : QP Z t) (h_k : QP Z k) (h_J0 : QPS Z J0) (h_M : QP Z M) :
    QP Z fun i => tSampleK (Fin (nf i)) (d i) (t i) (k i) (J0 i) (M i) := by
  unfold tSampleK; qp_pre; qp

theorem qp_tSample {ι : Type*} {Z : ι → ℕ} {nf d t l H M : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_t : QP Z t) (h_l : QP Z l) (h_H : QP Z H) (h_M : QP Z M) :
    QP Z fun i => tSample (Fin (nf i)) (d i) (t i) (l i) (H i) (M i) := by
  unfold tSample; qp_pre; qp

theorem qp_tRootTerm {ι : Type*} {Z : ι → ℕ} {nf d h S : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_h : QP Z h) (h_S : QP Z S) :
    QP Z fun i => tRootTerm (Fin (nf i)) (d i) (h i) (S i) := by
  unfold tRootTerm; qp_pre; qp

theorem qp_Sy0 {ι : Type*} {Z : ι → ℕ} {Dg Bg Np : ι → ℕ}
    (h_Dg : QPS Z Dg) (h_Bg : QPS Z Bg) (h_Np : QP Z Np) :
    QP Z fun i => Sy0 (Dg i) (Bg i) (Np i) := by
  unfold Sy0; qp_pre; qp

theorem qp_tPort {ι : Type*} {Z : ι → ℕ} {nf d H h TL Dg Bg Np : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_H : QP Z H) (h_h : QP Z h) (h_TL : QP Z TL) (h_Dg : QPS Z Dg) (h_Bg : QPS Z Bg) (h_Np : QP Z Np) :
    QP Z fun i => tPort (Fin (nf i)) (d i) (H i) (h i) (TL i) (Dg i) (Bg i) (Np i) := by
  unfold tPort; qp_pre; qp

theorem qp_SyA {ι : Type*} {Z : ι → ℕ} {Dg Bg Np : ι → ℕ}
    (h_Dg : QPS Z Dg) (h_Bg : QPS Z Bg) (h_Np : QP Z Np) :
    QP Z fun i => SyA (Dg i) (Bg i) (Np i) := by
  unfold SyA; qp_pre; qp

theorem qp_tStepR {ι : Type*} {Z : ι → ℕ} {nf d H h TL Dg Bg Np Sθ : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_H : QP Z H) (h_h : QP Z h) (h_TL : QP Z TL) (h_Dg : QPS Z Dg) (h_Bg : QPS Z Bg) (h_Np : QP Z Np) (h_Sθ : QP Z Sθ) :
    QP Z fun i => tStepR (Fin (nf i)) (d i) (H i) (h i) (TL i) (Dg i) (Bg i) (Np i) (Sθ i) := by
  unfold tStepR; qp_pre; qp

theorem qp_SR {ι : Type*} {Z : ι → ℕ} {d Sθ : ι → ℕ}
    (h_d : QP Z d) (h_Sθ : QP Z Sθ) :
    QP Z fun i => SR (d i) (Sθ i) := by
  unfold SR; qp_pre; qp

theorem qp_tDel {ι : Type*} {Z : ι → ℕ} {nf d H h TL Dg Bg Np Sθ N : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_H : QP Z H) (h_h : QP Z h) (h_TL : QP Z TL) (h_Dg : QPS Z Dg) (h_Bg : QPS Z Bg) (h_Np : QP Z Np) (h_Sθ : QP Z Sθ) (h_N : QP Z N) :
    QP Z fun i => tDel (Fin (nf i)) (d i) (H i) (h i) (TL i) (Dg i) (Bg i) (Np i) (Sθ i) (N i) := by
  unfold tDel; qp_pre; qp

theorem qp_tOrdCap {ι : Type*} {Z : ι → ℕ} {Se X n : ι → ℕ}
    (h_Se : QP Z Se) (h_X : QP Z X) (h_n : QP Z n) :
    QP Z fun i => tOrdCap (Se i) (X i) (n i) := by
  unfold tOrdCap; qp_pre; qp

theorem qp_Solve_levelBound {ι : Type*} {Z : ι → ℕ} {n σ : ι → ℕ}
    (h_n : QP Z n) (h_σ : QP Z σ) :
    QP Z fun i => Solve.levelBound (n i) (σ i) := by
  unfold Solve.levelBound; qp_pre; qp

theorem qp_Solve_minorBound {ι : Type*} {Z : ι → ℕ} {N B : ι → ℕ}
    (h_N : QP Z N) (h_B : QPS Z B) :
    QPS Z fun i => Solve.minorBound (N i) (B i) := by
  unfold Solve.minorBound; qp_pre; qp

theorem qp_sumSz {ι : Type*} {Z : ι → ℕ} {Nb S : ι → ℕ}
    (h_Nb : QP Z Nb) (h_S : QP Z S) :
    QP Z fun i => sumSz (Nb i) (S i) := by
  unfold sumSz; qp_pre; qp

theorem qp_solSig {ι : Type*} {Z : ι → ℕ} {N s : ι → ℕ}
    (h_N : QP Z N) (h_s : QP Z s) :
    QP Z fun i => solSig (N i) (s i) := by
  unfold solSig; qp_pre; qp

theorem qp_tSolve {ι : Type*} {Z : ι → ℕ} {Nb s : ι → ℕ}
    (h_Nb : QP Z Nb) (h_s : QP Z s) :
    QP Z fun i => tSolve (Nb i) (s i) := by
  unfold tSolve; qp_pre; qp

theorem qp_solDen {ι : Type*} {Z : ι → ℕ} {Nb s : ι → ℕ}
    (h_Nb : QP Z Nb) (h_s : QP Z s) :
    QPS Z fun i => solDen (Nb i) (s i) := by
  unfold solDen; qp_pre; qp

theorem qp_ixC {ι : Type*} {Z : ι → ℕ} {Nc : ι → ℕ}
    (h_Nc : QP Z Nc) :
    QP Z fun i => ixC (Nc i) := by
  unfold ixC; qp_pre; qp

theorem qp_tKer {ι : Type*} {Z : ι → ℕ} {nf d T h : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_T : QP Z T) (h_h : QP Z h) :
    QP Z fun i => tKer (Fin (nf i)) (d i) (T i) (h i) := by
  unfold tKer; qp_pre; qp

theorem qp_cPV {ι : Type*} {Z : ι → ℕ} {nf d S h Sc : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_S : QP Z S) (h_h : QP Z h) (h_Sc : QP Z Sc) :
    QP Z fun i => cPV (Fin (nf i)) (d i) (S i) (h i) (Sc i) := by
  unfold cPV; qp_pre; qp

theorem qp_SqP {ι : Type*} {Z : ι → ℕ} {Np Sc H : ι → ℕ}
    (h_Np : QP Z Np) (h_Sc : QP Z Sc) (h_H : QP Z H) :
    QP Z fun i => SqP (Np i) (Sc i) (H i) := by
  unfold SqP; qp_pre; qp

theorem qp_tPull {ι : Type*} {Z : ι → ℕ} {nf d H h Np Sc : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_H : QP Z H) (h_h : QP Z h) (h_Np : QP Z Np) (h_Sc : QP Z Sc) :
    QP Z fun i => tPull (Fin (nf i)) (d i) (H i) (h i) (Np i) (Sc i) := by
  unfold tPull; qp_pre; qp

theorem qp_sFit {ι : Type*} {Z : ι → ℕ} {H h SW St : ι → ℕ}
    (h_H : QP Z H) (h_h : QP Z h) (h_SW : QP Z SW) (h_St : QP Z St) :
    QP Z fun i => sFit (H i) (h i) (SW i) (St i) := by
  unfold sFit; qp_pre; qp

theorem qp_Sb {ι : Type*} {Z : ι → ℕ} {Ns H h SW St : ι → ℕ}
    (h_Ns : QP Z Ns) (h_H : QP Z H) (h_h : QP Z h) (h_SW : QP Z SW) (h_St : QP Z St) :
    QP Z fun i => Sb (Ns i) (H i) (h i) (SW i) (St i) := by
  unfold Sb; qp_pre; qp

theorem qp_Sfrac {ι : Type*} {Z : ι → ℕ} {Sx J : ι → ℕ}
    (h_Sx : QP Z Sx) (h_J : QP Z J) :
    QP Z fun i => Sfrac (Sx i) (J i) := by
  unfold Sfrac; qp_pre; qp

theorem qp_Scoef {ι : Type*} {Z : ι → ℕ} {Sx J : ι → ℕ}
    (h_Sx : QP Z Sx) (h_J : QP Z J) :
    QP Z fun i => Scoef (Sx i) (J i) := by
  unfold Scoef; qp_pre; qp

theorem qp_Scb {ι : Type*} {Z : ι → ℕ} {Sb0 Sx J : ι → ℕ}
    (h_Sb0 : QP Z Sb0) (h_Sx : QP Z Sx) (h_J : QP Z J) :
    QP Z fun i => Scb (Sb0 i) (Sx i) (J i) := by
  unfold Scb; qp_pre; qp

theorem qp_tCoef {ι : Type*} {Z : ι → ℕ} {Nc Sx J : ι → ℕ}
    (h_Nc : QP Z Nc) (h_Sx : QP Z Sx) (h_J : QP Z J) :
    QP Z fun i => tCoef (Nc i) (Sx i) (J i) := by
  unfold tCoef; qp_pre; qp

theorem qp_tConstB {ι : Type*} {Z : ι → ℕ} {Nc Sb0 Sx J : ι → ℕ}
    (h_Nc : QP Z Nc) (h_Sb0 : QP Z Sb0) (h_Sx : QP Z Sx) (h_J : QP Z J) :
    QP Z fun i => tConstB (Nc i) (Sb0 i) (Sx i) (J i) := by
  unfold tConstB; qp_pre; qp

theorem qp_S3 {ι : Type*} {Z : ι → ℕ} {Ns d1 J S : ι → ℕ}
    (h_Ns : QP Z Ns) (h_d1 : QP Z d1) (h_J : QP Z J) (h_S : QP Z S) :
    QP Z fun i => S3 (Ns i) (d1 i) (J i) (S i) := by
  unfold S3; qp_pre; qp

theorem qp_T3 {ι : Type*} {Z : ι → ℕ} {Ns d1 J c S : ι → ℕ}
    (h_Ns : QP Z Ns) (h_d1 : QP Z d1) (h_J : QP Z J) (h_c : QP Z c) (h_S : QP Z S) :
    QP Z fun i => T3 (Ns i) (d1 i) (J i) (c i) (S i) := by
  unfold T3; qp_pre; qp

theorem qp_Sterm {ι : Type*} {Z : ι → ℕ} {SW SK Sx J : ι → ℕ}
    (h_SW : QP Z SW) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_J : QP Z J) :
    QP Z fun i => Sterm (SW i) (SK i) (Sx i) (J i) := by
  unfold Sterm; qp_pre; qp

theorem qp_tCT {ι : Type*} {Z : ι → ℕ} {Ns d Ncb SW SK Sx J : ι → ℕ}
    (h_Ns : QP Z Ns) (h_d : QP Z d) (h_Ncb : QP Z Ncb) (h_SW : QP Z SW) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_J : QP Z J) :
    QP Z fun i => tCT (Ns i) (d i) (Ncb i) (SW i) (SK i) (Sx i) (J i) := by
  unfold tCT; qp_pre; qp

theorem qp_SMC {ι : Type*} {Z : ι → ℕ} {Ns d J SW SK Sx Sc2 : ι → ℕ}
    (h_Ns : QP Z Ns) (h_d : QP Z d) (h_J : QP Z J) (h_SW : QP Z SW) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_Sc2 : QP Z Sc2) :
    QP Z fun i => SMC (Ns i) (d i) (J i) (SW i) (SK i) (Sx i) (Sc2 i) := by
  unfold SMC; qp_pre; qp

theorem qp_tCE {ι : Type*} {Z : ι → ℕ} {Ns d Ncb SW SK Sx J Sc2 : ι → ℕ}
    (h_Ns : QP Z Ns) (h_d : QP Z d) (h_Ncb : QP Z Ncb) (h_SW : QP Z SW) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_J : QP Z J) (h_Sc2 : QP Z Sc2) :
    QP Z fun i => tCE (Ns i) (d i) (Ncb i) (SW i) (SK i) (Sx i) (J i) (Sc2 i) := by
  unfold tCE; qp_pre; qp

theorem qp_Srt {ι : Type*} {Z : ι → ℕ} {SW SK Sx Sb0 J : ι → ℕ}
    (h_SW : QP Z SW) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_Sb0 : QP Z Sb0) (h_J : QP Z J) :
    QP Z fun i => Srt (SW i) (SK i) (Sx i) (Sb0 i) (J i) := by
  unfold Srt; qp_pre; qp

theorem qp_tCRT {ι : Type*} {Z : ι → ℕ} {Ns d Ncb SW SK Sx Sb0 J : ι → ℕ}
    (h_Ns : QP Z Ns) (h_d : QP Z d) (h_Ncb : QP Z Ncb) (h_SW : QP Z SW) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_Sb0 : QP Z Sb0) (h_J : QP Z J) :
    QP Z fun i => tCRT (Ns i) (d i) (Ncb i) (SW i) (SK i) (Sx i) (Sb0 i) (J i) := by
  unfold tCRT; qp_pre; qp

theorem qp_SRC {ι : Type*} {Z : ι → ℕ} {Ns d J SW SK Sx Sb0 : ι → ℕ}
    (h_Ns : QP Z Ns) (h_d : QP Z d) (h_J : QP Z J) (h_SW : QP Z SW) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_Sb0 : QP Z Sb0) :
    QP Z fun i => SRC (Ns i) (d i) (J i) (SW i) (SK i) (Sx i) (Sb0 i) := by
  unfold SRC; qp_pre; qp

theorem qp_tCR {ι : Type*} {Z : ι → ℕ} {Ns d Ncb SW SK Sx Sb0 J : ι → ℕ}
    (h_Ns : QP Z Ns) (h_d : QP Z d) (h_Ncb : QP Z Ncb) (h_SW : QP Z SW) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_Sb0 : QP Z Sb0) (h_J : QP Z J) :
    QP Z fun i => tCR (Ns i) (d i) (Ncb i) (SW i) (SK i) (Sx i) (Sb0 i) (J i) := by
  unfold tCR; qp_pre; qp

theorem qp_Suk {ι : Type*} {Z : ι → ℕ} {Sβ SK : ι → ℕ}
    (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) :
    QP Z fun i => Suk (Sβ i) (SK i) := by
  unfold Suk; qp_pre; qp

theorem qp_Su {ι : Type*} {Z : ι → ℕ} {Ns Sb0 Sβ SK : ι → ℕ}
    (h_Ns : QP Z Ns) (h_Sb0 : QP Z Sb0) (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) :
    QP Z fun i => Su (Ns i) (Sb0 i) (Sβ i) (SK i) := by
  unfold Su; qp_pre; qp

theorem qp_tUs {ι : Type*} {Z : ι → ℕ} {Ns Ncb Sβ SK : ι → ℕ}
    (h_Ns : QP Z Ns) (h_Ncb : QP Z Ncb) (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) :
    QP Z fun i => tUs (Ns i) (Ncb i) (Sβ i) (SK i) := by
  unfold tUs; qp_pre; qp

theorem qp_tU {ι : Type*} {Z : ι → ℕ} {Ns Ncb Sβ SK : ι → ℕ}
    (h_Ns : QP Z Ns) (h_Ncb : QP Z Ncb) (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) :
    QP Z fun i => tU (Ns i) (Ncb i) (Sβ i) (SK i) := by
  unfold tU; qp_pre; qp

theorem qp_SE {ι : Type*} {Z : ι → ℕ} {Ns Sb0 Sβ SK Sx J : ι → ℕ}
    (h_Ns : QP Z Ns) (h_Sb0 : QP Z Sb0) (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_J : QP Z J) :
    QP Z fun i => SE (Ns i) (Sb0 i) (Sβ i) (SK i) (Sx i) (J i) := by
  unfold SE; qp_pre; qp

theorem qp_tEQ {ι : Type*} {Z : ι → ℕ} {Ns Ncb Sb0 Sβ SK Sx J : ι → ℕ}
    (h_Ns : QP Z Ns) (h_Ncb : QP Z Ncb) (h_Sb0 : QP Z Sb0) (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_J : QP Z J) :
    QP Z fun i => tEQ (Ns i) (Ncb i) (Sb0 i) (Sβ i) (SK i) (Sx i) (J i) := by
  unfold tEQ; qp_pre; qp

theorem qp_SAt {ι : Type*} {Z : ι → ℕ} {SW Ns Sb0 Sβ SK Sx J : ι → ℕ}
    (h_SW : QP Z SW) (h_Ns : QP Z Ns) (h_Sb0 : QP Z Sb0) (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_J : QP Z J) :
    QP Z fun i => SAt (SW i) (Ns i) (Sb0 i) (Sβ i) (SK i) (Sx i) (J i) := by
  unfold SAt; qp_pre; qp

theorem qp_SA {ι : Type*} {Z : ι → ℕ} {d Ns J SW Sb0 Sβ SK Sx : ι → ℕ}
    (h_d : QP Z d) (h_Ns : QP Z Ns) (h_J : QP Z J) (h_SW : QP Z SW) (h_Sb0 : QP Z Sb0) (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) (h_Sx : QP Z Sx) :
    QP Z fun i => SA (d i) (Ns i) (J i) (SW i) (Sb0 i) (Sβ i) (SK i) (Sx i) := by
  unfold SA; qp_pre; qp

theorem qp_SBt {ι : Type*} {Z : ι → ℕ} {Sβ SK : ι → ℕ}
    (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) :
    QP Z fun i => SBt (Sβ i) (SK i) := by
  unfold SBt; qp_pre; qp

theorem qp_SB {ι : Type*} {Z : ι → ℕ} {d Ns J Sβ SK : ι → ℕ}
    (h_d : QP Z d) (h_Ns : QP Z Ns) (h_J : QP Z J) (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) :
    QP Z fun i => SB (d i) (Ns i) (J i) (Sβ i) (SK i) := by
  unfold SB; qp_pre; qp

theorem qp_Ssig {ι : Type*} {Z : ι → ℕ} {d Ns J SW Sb0 Sβ SK Sx Sc2 : ι → ℕ}
    (h_d : QP Z d) (h_Ns : QP Z Ns) (h_J : QP Z J) (h_SW : QP Z SW) (h_Sb0 : QP Z Sb0) (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_Sc2 : QP Z Sc2) :
    QP Z fun i => Ssig (d i) (Ns i) (J i) (SW i) (Sb0 i) (Sβ i) (SK i) (Sx i) (Sc2 i) := by
  unfold Ssig; qp_pre; qp

theorem qp_tAt {ι : Type*} {Z : ι → ℕ} {Ns Ncb d SW Sb0 Sβ SK Sx J : ι → ℕ}
    (h_Ns : QP Z Ns) (h_Ncb : QP Z Ncb) (h_d : QP Z d) (h_SW : QP Z SW) (h_Sb0 : QP Z Sb0) (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_J : QP Z J) :
    QP Z fun i => tAt (Ns i) (Ncb i) (d i) (SW i) (Sb0 i) (Sβ i) (SK i) (Sx i) (J i) := by
  unfold tAt; qp_pre; qp

theorem qp_tA {ι : Type*} {Z : ι → ℕ} {Ns Ncb d SW Sb0 Sβ SK Sx J : ι → ℕ}
    (h_Ns : QP Z Ns) (h_Ncb : QP Z Ncb) (h_d : QP Z d) (h_SW : QP Z SW) (h_Sb0 : QP Z Sb0) (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_J : QP Z J) :
    QP Z fun i => tA (Ns i) (Ncb i) (d i) (SW i) (Sb0 i) (Sβ i) (SK i) (Sx i) (J i) := by
  unfold tA; qp_pre; qp

theorem qp_tBt {ι : Type*} {Z : ι → ℕ} {Ns Ncb Sβ SK : ι → ℕ}
    (h_Ns : QP Z Ns) (h_Ncb : QP Z Ncb) (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) :
    QP Z fun i => tBt (Ns i) (Ncb i) (Sβ i) (SK i) := by
  unfold tBt; qp_pre; qp

theorem qp_tB {ι : Type*} {Z : ι → ℕ} {Ns Ncb d J Sβ SK : ι → ℕ}
    (h_Ns : QP Z Ns) (h_Ncb : QP Z Ncb) (h_d : QP Z d) (h_J : QP Z J) (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) :
    QP Z fun i => tB (Ns i) (Ncb i) (d i) (J i) (Sβ i) (SK i) := by
  unfold tB; qp_pre; qp

theorem qp_tObj {ι : Type*} {Z : ι → ℕ} {Ns Ncb d SW Sb0 Sβ SK Sx J Sc2 : ι → ℕ}
    (h_Ns : QP Z Ns) (h_Ncb : QP Z Ncb) (h_d : QP Z d) (h_SW : QP Z SW) (h_Sb0 : QP Z Sb0) (h_Sβ : QP Z Sβ) (h_SK : QP Z SK) (h_Sx : QP Z Sx) (h_J : QP Z J) (h_Sc2 : QP Z Sc2) :
    QP Z fun i => tObj (Ns i) (Ncb i) (d i) (SW i) (Sb0 i) (Sβ i) (SK i) (Sx i) (J i) (Sc2 i) := by
  unfold tObj; qp_pre; qp

theorem qp_SLim {ι : Type*} {Z : ι → ℕ} {d m St Sth : ι → ℕ}
    (h_d : QP Z d) (h_m : QP Z m) (h_St : QP Z St) (h_Sth : QP Z Sth) :
    QP Z fun i => SLim (d i) (m i) (St i) (Sth i) := by
  unfold SLim; qp_pre; qp

theorem qp_tAcc {ι : Type*} {Z : ι → ℕ} {d m St Sth Ssg : ι → ℕ}
    (h_d : QP Z d) (h_m : QP Z m) (h_St : QP Z St) (h_Sth : QP Z Sth) (h_Ssg : QP Z Ssg) :
    QP Z fun i => tAcc (d i) (m i) (St i) (Sth i) (Ssg i) := by
  unfold tAcc; qp_pre; qp

theorem qp_SLoss {ι : Type*} {Z : ι → ℕ} {Ns SW Sp Sr : ι → ℕ}
    (h_Ns : QP Z Ns) (h_SW : QP Z SW) (h_Sp : QP Z Sp) (h_Sr : QP Z Sr) :
    QP Z fun i => SLoss (Ns i) (SW i) (Sp i) (Sr i) := by
  unfold SLoss; qp_pre; qp

theorem qp_tLoss {ι : Type*} {Z : ι → ℕ} {Ns SW Sp Sr : ι → ℕ}
    (h_Ns : QP Z Ns) (h_SW : QP Z SW) (h_Sp : QP Z Sp) (h_Sr : QP Z Sr) :
    QP Z fun i => tLoss (Ns i) (SW i) (Sp i) (Sr i) := by
  unfold tLoss; qp_pre; qp

theorem qp_tExAcc {ι : Type*} {Z : ι → ℕ} {St Sth Sl : ι → ℕ}
    (h_St : QP Z St) (h_Sth : QP Z Sth) (h_Sl : QP Z Sl) :
    QP Z fun i => tExAcc (St i) (Sth i) (Sl i) := by
  unfold tExAcc; qp_pre; qp

theorem qp_Ncbf {ι : Type*} {Z : ι → ℕ} {d m Ns : ι → ℕ}
    (h_d : QP Z d) (h_m : QP Z m) (h_Ns : QP Z Ns) :
    QP Z fun i => Ncbf (d i) (m i) (Ns i) := by
  unfold Ncbf; qp_pre; qp

theorem qp_sChkf {ι : Type*} {Z : ι → ℕ} {d H l m Ns SW Sx Sb0 : ι → ℕ}
    (h_d : QP Z d) (h_H : QP Z H) (h_l : QP Z l) (h_m : QP Z m) (h_Ns : QP Z Ns) (h_SW : QP Z SW) (h_Sx : QP Z Sx) (h_Sb0 : QP Z Sb0) :
    QP Z fun i => sChkf (d i) (H i) (l i) (m i) (Ns i) (SW i) (Sx i) (Sb0 i) := by
  unfold sChkf; qp_pre; qp

theorem qp_Sβf {ι : Type*} {Z : ι → ℕ} {d H l m Ns SW Sx Sb0 : ι → ℕ}
    (h_d : QP Z d) (h_H : QP Z H) (h_l : QP Z l) (h_m : QP Z m) (h_Ns : QP Z Ns) (h_SW : QP Z SW) (h_Sx : QP Z Sx) (h_Sb0 : QP Z Sb0) :
    QP Z fun i => Sβf (d i) (H i) (l i) (m i) (Ns i) (SW i) (Sx i) (Sb0 i) := by
  unfold Sβf; qp_pre; qp

theorem qp_tCheck {ι : Type*} {Z : ι → ℕ} {nf d H l m Ns SW Sx Sb0 St Sth : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_H : QP Z H) (h_l : QP Z l) (h_m : QP Z m) (h_Ns : QP Z Ns) (h_SW : QP Z SW) (h_Sx : QP Z Sx) (h_Sb0 : QP Z Sb0) (h_St : QP Z St) (h_Sth : QP Z Sth) :
    QP Z fun i => tCheck (Fin (nf i)) (d i) (H i) (l i) (m i) (Ns i) (SW i) (Sx i) (Sb0 i) (St i) (Sth i) := by
  unfold tCheck; qp_pre; qp

theorem qp_tFE {ι : Type*} {Z : ι → ℕ} {Ns SK Sc SW : ι → ℕ}
    (h_Ns : QP Z Ns) (h_SK : QP Z SK) (h_Sc : QP Z Sc) (h_SW : QP Z SW) :
    QP Z fun i => tFE (Ns i) (SK i) (Sc i) (SW i) := by
  unfold tFE; qp_pre; qp

theorem qp_Spf {ι : Type*} {Z : ι → ℕ} {Ns H h SW St : ι → ℕ}
    (h_Ns : QP Z Ns) (h_H : QP Z H) (h_h : QP Z h) (h_SW : QP Z SW) (h_St : QP Z St) :
    QP Z fun i => Spf (Ns i) (H i) (h i) (SW i) (St i) := by
  unfold Spf; qp_pre; qp

theorem qp_tPr {ι : Type*} {Z : ι → ℕ} {Ns H h SW St : ι → ℕ}
    (h_Ns : QP Z Ns) (h_H : QP Z H) (h_h : QP Z h) (h_SW : QP Z SW) (h_St : QP Z St) :
    QP Z fun i => tPr (Ns i) (H i) (h i) (SW i) (St i) := by
  unfold tPr; qp_pre; qp

theorem qp_tLvl {ι : Type*} {Z : ι → ℕ} {nf d H h l m Ns Np Sc SW St Sth Sb0 : ι → ℕ}
    (h_nf : QP Z nf) (h_d : QP Z d) (h_H : QP Z H) (h_h : QP Z h) (h_l : QP Z l) (h_m : QP Z m) (h_Ns : QP Z Ns) (h_Np : QP Z Np) (h_Sc : QP Z Sc) (h_SW : QP Z SW) (h_St : QP Z St) (h_Sth : QP Z Sth) (h_Sb0 : QP Z Sb0) :
    QP Z fun i => tLvl (Fin (nf i)) (d i) (H i) (h i) (l i) (m i) (Ns i) (Np i) (Sc i) (SW i) (St i) (Sth i) (Sb0 i) := by
  unfold tLvl; qp_pre; qp

theorem qp_s16 {ι : Type*} {Z : ι → ℕ} {d n : ι → ℕ}
    (h_d : QP Z d) (h_n : QP Z n) :
    QP Z fun i => s16 (d i) (n i) := by
  unfold s16; qp_pre; qp

theorem qp_SthP {ι : Type*} {Z : ι → ℕ} {d n Se : ι → ℕ}
    (h_d : QP Z d) (h_n : QP Z n) (h_Se : QP Z Se) :
    QP Z fun i => SthP (d i) (n i) (Se i) := by
  unfold SthP; qp_pre; qp

theorem qp_shP {ι : Type*} {Z : ι → ℕ} {h : ι → ℕ}
    (h_h : QP Z h) :
    QP Z fun i => shP (h i) := by
  unfold shP; qp_pre; qp

theorem qp_StauP {ι : Type*} {Z : ι → ℕ} {d n Se h : ι → ℕ}
    (h_d : QP Z d) (h_n : QP Z n) (h_Se : QP Z Se) (h_h : QP Z h) :
    QP Z fun i => StauP (d i) (n i) (Se i) (h i) := by
  unfold StauP; qp_pre; qp

theorem qp_sbP {ι : Type*} {Z : ι → ℕ} {d n : ι → ℕ}
    (h_d : QP Z d) (h_n : QP Z n) :
    QP Z fun i => sbP (d i) (n i) := by
  unfold sbP; qp_pre; qp

theorem qp_SAP {ι : Type*} {Z : ι → ℕ} {d n l : ι → ℕ}
    (h_d : QP Z d) (h_n : QP Z n) (h_l : QP Z l) :
    QP Z fun i => SAP (d i) (n i) (l i) := by
  unfold SAP; qp_pre; qp

theorem qp_SRP {ι : Type*} {Z : ι → ℕ} {d n l : ι → ℕ}
    (h_d : QP Z d) (h_n : QP Z n) (h_l : QP Z l) :
    QP Z fun i => SRP (d i) (n i) (l i) := by
  unfold SRP; qp_pre; qp

theorem qp_SzetaP {ι : Type*} {Z : ι → ℕ} {d n Se h l : ι → ℕ}
    (h_d : QP Z d) (h_n : QP Z n) (h_Se : QP Z Se) (h_h : QP Z h) (h_l : QP Z l) :
    QP Z fun i => SzetaP (d i) (n i) (Se i) (h i) (l i) := by
  unfold SzetaP; qp_pre; qp

theorem qp_sJP {ι : Type*} {Z : ι → ℕ} {d n l : ι → ℕ}
    (h_d : QP Z d) (h_n : QP Z n) (h_l : QP Z l) :
    QP Z fun i => sJP (d i) (n i) (l i) := by
  unfold sJP; qp_pre; qp

theorem qp_sHP {ι : Type*} {Z : ι → ℕ} {n : ι → ℕ}
    (h_n : QP Z n) :
    QP Z fun i => sHP (n i) := by
  unfold sHP; qp_pre; qp

theorem qp_SXP {ι : Type*} {Z : ι → ℕ} {d n Se h l : ι → ℕ}
    (h_d : QP Z d) (h_n : QP Z n) (h_Se : QP Z Se) (h_h : QP Z h) (h_l : QP Z l) :
    QP Z fun i => SXP (d i) (n i) (Se i) (h i) (l i) := by
  unfold SXP; qp_pre; qp

theorem qp_UP {ι : Type*} {Z : ι → ℕ} {d n Se h l : ι → ℕ}
    (h_d : QP Z d) (h_n : QP Z n) (h_Se : QP Z Se) (h_h : QP Z h) (h_l : QP Z l) :
    QP Z fun i => UP (d i) (n i) (Se i) (h i) (l i) := by
  unfold UP; qp_pre; qp

theorem qp_tOrd1 {ι : Type*} {Z : ι → ℕ} {Mx St : ι → ℕ}
    (h_Mx : QP Z Mx) (h_St : QP Z St) :
    QP Z fun i => tOrd1 (Mx i) (St i) := by
  unfold tOrd1; qp_pre; qp

theorem qp_tLeast {ι : Type*} {Z : ι → ℕ} {St : ι → ℕ}
    (h_St : QP Z St) :
    QP Z fun i => tLeast (St i) := by
  unfold tLeast; qp_pre; qp

theorem qp_tPar {ι : Type*} {Z : ι → ℕ} {d n Se h l : ι → ℕ}
    (h_d : QP Z d) (h_n : QP Z n) (h_Se : QP Z Se) (h_h : QP Z h) (h_l : QP Z l) :
    QP Z fun i => tPar (d i) (n i) (Se i) (h i) (l i) := by
  unfold tPar; qp

theorem qp_tAccQ {ι : Type*} {Z : ι → ℕ} {Se : ι → ℕ}
    (h_Se : QP Z Se) :
    QP Z fun i => tAccQ (Se i) := by
  unfold tAccQ; qp_pre; qp

end CriticalCounting.Walks.Cost
