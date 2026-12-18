import CriticalCounting.Walks.Cost.HCLevelObj

/-!
# Walks/Cost/HCLevelSpec: the level step satisfies `LevelSpec` (explicit `TL`, `Dg`, `Bg`, `Np`)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3
"Arithmetic":

> All sizes and reciprocal tolerances through this trial are bounded by
> `exp(poly_Δ(1+log((n+2)/ε)))`. All calculations can use rationals. … Rounding each response
> anew bounds its bit length. Markov probabilities have polynomial bit length. Clearing
> denominators and bounding minors gives polynomial bit length in the listed sizes for all solves.

## Main result

**`lvlSpec`**: for `PortInj P`, `0 < d` and `1 ≤ pp.M`, the mirror `lvlStepM P`
(`HCLevelDefs.lean`) satisfies HC-cost-pre's interface
`LevelSpec P (lvlStepM P) pp (TLv V d pp) (DgV V d pp) (DgV V d pp) (NsV V d pp)` with

* `NsV = M·|V|(d+1)` (the sample size bound, HC-sample's `length_sampleK_le`), used as the bound
  `Np` on the number of predictor points;
* `DgV = solDen NsV sFit` (`= Bg`): one common denominator `D ≤ DgV` per output predictor and
  coefficients bounded by `DgV` — Cramer's rule for the single fit solve
  (`HCLevelBase.solve_grid`), where the entries of the fit system have size
  `≤ sFit = 2((H+3) + (6h+2) + SW) + 1 + (2 sizeQ τ + 17)` independently of the input predictor
  (the responses are rounded anew);
* `TLv = ∑_{t ≤ H} tSample(t) + tLevelOn`, with `tLevelOn` (`tLvl`) the sum of the explicit
  bounds of every table of `lvlOnM` (pulls, responses, kernels, fit system, solve, predictions,
  loss and exact test, check matrices, check solve, objective, test (3.11)).

The sum over `t ≤ H` replaces a monotonicity argument for HC-cost-pre's `tSample`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith
open CriticalCounting.Walks.HardCore.Alg (Par Pred)

/-! ## The check stage -/

/-- Dimension bound of the check system. -/
def Ncbf (d m Ns : ℕ) : ℕ := (d + 1) * ((2 * m + 1) * Ns)

/-- Entry size bound of the check system. -/
def sChkf (d H l m Ns SW Sx Sb0 : ℕ) : ℕ :=
  SMC Ns d (2 * m + 1) SW (H + 3) Sx (6 * l + 2) + SRC Ns d (2 * m + 1) SW (H + 3) Sx Sb0

/-- Size bound of the check auxiliaries. -/
def Sβf (d H l m Ns SW Sx Sb0 : ℕ) : ℕ :=
  gsz (solDen (Ncbf d m Ns) (sChkf d H l m Ns SW Sx Sb0))
    (solDen (Ncbf d m Ns) (sChkf d H l m Ns SW Sx Sb0))

/-- Time bound of the check stage. -/
def tCheck (V : Type) [Fintype V] (d H l m Ns SW Sx Sb0 St Sth : ℕ) : ℕ :=
  (Ns * (Ns * (tKer V d H l + 1) + 2) + 1) + (2 * l) * ((2 * l + 1) * 3 + 3) ^ 2 +
  (Ncbf d m Ns * (Ncbf d m Ns * (tCE Ns d (Ncbf d m Ns) SW (H + 3) Sx (2 * m + 1) (6 * l + 2) + 1)
    + 2) + 1) +
  (Ncbf d m Ns * (tCR Ns d (Ncbf d m Ns) SW (H + 3) Sx Sb0 (2 * m + 1) + 1) + 1) +
  tSolve (Ncbf d m Ns) (sChkf d H l m Ns SW Sx Sb0) +
  tObj Ns (Ncbf d m Ns) d SW Sb0 (Sβf d H l m Ns SW Sx Sb0) (H + 3) Sx (2 * m + 1) (6 * l + 2) +
  tAcc d m St Sth (Ssig d Ns (2 * m + 1) SW Sb0 (Sβf d H l m Ns SW Sx Sb0) (H + 3) Sx (6 * l + 2))

/-- `tabF_val` with a non-`rfl` proof: `simp` then rewrites with a proof term instead of by
definitional unfolding, which keeps the kernel from unfolding the (expensive) entries. -/
theorem tabF_val' {α : Type} {s : ℕ} (f : Fin s → TimeM α) : (tabF f).val = fun j => (f j).val :=
  Eq.symm (Eq.symm rfl)

theorem powQ_half_time (h : ℕ) :
    (powQ 2⁻¹ (2 * h)).time ≤ (2 * h) * ((2 * h + 1) * 3 + 3) ^ 2 := by
  have := powQ_time (2⁻¹ : ℚ) (2 * h)
  have e : sizeQ (2⁻¹ : ℚ) = 3 := by unfold sizeQ; simp; decide
  rwa [e] at this

theorem gsz_le_of_grid {x : ℚ} {D D' B : ℕ} (hD : 0 < D) (hDD : D ≤ D') (h : OnGrid D B x) :
    sizeQ x ≤ gsz D' B := (h.sizeQ_le hD).trans (gsz_mono hDD le_rfl)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

theorem checkStageM_time_le (pp : Par) {t N Ns : ℕ} (ht : t ≤ pp.H) (hN : N ≤ Ns)
    (pts : Fin N → Word d t) (W : Fin N → ℚ) (x : Fin N → Fin (d + 1) → ℚ) {SW Sx Sb0 St Sth : ℕ}
    (hW : ∀ k, sizeQ (W k) ≤ SW) (hx : ∀ k i, sizeQ (x k i) ≤ Sx) (hb0 : sizeQ pp.b0 ≤ Sb0)
    (hτ : sizeQ pp.τ ≤ St) (hθ : sizeQ pp.θ ≤ Sth) :
    (checkStageM P st pp pts W x).time ≤ tCheck V d pp.H pp.l pp.m Ns SW Sx Sb0 St Sth := by
  unfold checkStageM
  set J := 2 * pp.m + 1 with hJ
  set Ncb := Ncbf d pp.m Ns with hNcb
  have hNc : (d + 1) * (J * N) ≤ Ncb := by
    rw [hNcb]; unfold Ncbf; rw [← hJ]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hN)
  set sC := sChkf d pp.H pp.l pp.m Ns SW Sx Sb0 with hsC
  set Sβ := Sβf d pp.H pp.l pp.m Ns SW Sx Sb0 with hSβ
  refine le_trans (b := (Ns * (Ns * (tKer V d pp.H pp.l + 1) + 2) + 1) +
    ((2 * pp.l) * ((2 * pp.l + 1) * 3 + 3) ^ 2 +
    ((Ncb * (Ncb * (tCE Ns d Ncb SW (pp.H + 3) Sx J (6 * pp.l + 2) + 1) + 2) + 1) +
    ((Ncb * (tCR Ns d Ncb SW (pp.H + 3) Sx Sb0 J + 1) + 1) +
    (tSolve Ncb sC + (tObj Ns Ncb d SW Sb0 Sβ (pp.H + 3) Sx J (6 * pp.l + 2) +
    tAcc d pp.m St Sth (Ssig d Ns J SW Sb0 Sβ (pp.H + 3) Sx (6 * pp.l + 2)))))))) ?_
    (by unfold tCheck; rw [← hNcb, ← hsC, ← hSβ, ← hJ]; omega)
  -- the order-`l` kernel
  refine tb (fun K : Fin N → Fin N → ℚ => ∀ k k', sizeQ (K k k') ≤ pp.H + 3)
    ((tabF2_time_le _ (c := tKer V d pp.H pp.l) fun k k' =>
      kerEntryM_time_le' P st pp.l ht (pts k) (pts k')).trans
      (Nat.add_le_add_right (Nat.mul_le_mul hN (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ hN) _)) _))
    (fun k k' => by
      simp only [tabF_val', kerEntryM_val]
      exact (sizeQ_ker_le P st pp.l (pts k) (pts k')).trans (by omega)) fun Kl hK => ?_
  -- `2^{-2l}`
  refine tb (fun c : ℚ => sizeQ c ≤ 6 * pp.l + 2) (powQ_half_time pp.l)
    (by rw [powQ_val]; exact sizeQ_c2_le pp.l) fun c2l hc2 => ?_
  -- the matrix of (3.10)
  refine tb (fun M : Fin ((d + 1) * (J * N)) → Fin ((d + 1) * (J * N)) → ℚ =>
      ∀ v v', sizeQ (M v v') ≤ SMC Ns d J SW (pp.H + 3) Sx (6 * pp.l + 2))
    ((tabF2_time_le _ (c := tCE Ns d Ncb SW (pp.H + 3) Sx J (6 * pp.l + 2)) fun v v' =>
      checkEntryM_time_le J hN hNc W Kl x hW hK hx hc2 v v').trans
      (Nat.add_le_add_right (Nat.mul_le_mul hNc (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ hNc) _)) _))
    (fun v v' => by
      simp only [tabF_val']
      exact checkEntryM_size J hN W Kl x hW hK hx hc2 v v') fun MC hMC => ?_
  -- the right-hand side of (3.10)
  refine tb (fun y : Fin ((d + 1) * (J * N)) → ℚ => ∀ v, sizeQ (y v) ≤ SRC Ns d J SW (pp.H + 3) Sx Sb0)
    ((tabF_time_le _ (c := tCR Ns d Ncb SW (pp.H + 3) Sx Sb0 J) fun v =>
      checkRhsEntryM_time_le J hN hNc pp.b0 W Kl x hb0 hW hK hx v).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hNc) _))
    (fun v => by
      simp only [tabF_val']
      exact checkRhsEntryM_size J hN pp.b0 W Kl x hb0 hW hK hx v) fun yC hyC => ?_
  -- the solve
  have hA : ∀ v v', sizeQ (MC v v') ≤ sC := fun v v' => (hMC v v').trans (by
    rw [hsC]; unfold sChkf; rw [← hJ]; omega)
  have hy : ∀ v, sizeQ (yC v) ≤ sC := fun v => (hyC v).trans (by
    rw [hsC]; unfold sChkf; rw [← hJ]; omega)
  refine tb (fun β : Fin ((d + 1) * (J * N)) → ℚ => ∀ v, sizeQ (β v) ≤ Sβ)
    (solveM_time_nb hNc MC yC hA hy) (by
      rw [solveM_val_fn]
      obtain ⟨D, hD, hDD, hg⟩ := solve_grid hNc MC yC hA hy
      intro v
      rw [hSβ]; unfold Sβf
      rw [← hsC]
      exact gsz_le_of_grid hD hDD (hg v)) fun βf hβ => ?_
  -- the objective and the test
  refine tb (fun σ : ℚ => sizeQ σ ≤ Ssig d Ns J SW Sb0 Sβ (pp.H + 3) Sx (6 * pp.l + 2))
    (objQM_time_le J hN hNc hb0 W Kl x βf hW hβ hK hx hc2)
    (objQM_size J hN hb0 W Kl x βf hW hβ hK hx hc2) fun σ hσ => ?_
  exact acceptQM_time_le d pp.m hτ hθ hσ

/-! ## The fit stage tables -/

/-- Time bound of one entry of the fit system. -/
def tFE (Ns SK Sc SW : ℕ) : ℕ :=
  Ns * Ns + (2 * Nat.size Ns + 1) + Ns + 2 * (2 * (SK + Sc + SW + 1) + 1) ^ 2

theorem fitEntryM_size {N : ℕ} (Kh : Fin N → Fin N → ℚ) (W : Fin N → ℚ) (c2h : ℚ)
    {SK Sc SW : ℕ} (hK : ∀ k k', sizeQ (Kh k k') ≤ SK) (hW : ∀ k, sizeQ (W k) ≤ SW)
    (hc : sizeQ c2h ≤ Sc) (k k' : Fin N) :
    sizeQ (fitEntryM Kh W c2h k k').val ≤ 2 * (SK + (Sc + SW + 1)) + 1 := by
  unfold fitEntryM
  simp only [val_bind', read2_val, val_charge, addQ_v]
  have key : ∀ z : ℚ, sizeQ z ≤ Sc + SW + 1 → sizeQ (Kh k k' + z) ≤ 2 * (SK + (Sc + SW + 1)) + 1 :=
    fun z hz => (sizeQ_add_le _ _).trans (by have := hK k k'; omega)
  refine key _ (condM_val_size _ ?_)
  simp only [val_bind', readF, val_charge, divQ_v]
  exact (sizeQ_div_le _ _).trans (by have := hW k; omega)

theorem fitEntryM_time_le {N Ns : ℕ} (hN : N ≤ Ns) (Kh : Fin N → Fin N → ℚ) (W : Fin N → ℚ)
    (c2h : ℚ) {SK Sc SW : ℕ} (hK : ∀ k k', sizeQ (Kh k k') ≤ SK) (hW : ∀ k, sizeQ (W k) ≤ SW)
    (hc : sizeQ c2h ≤ Sc) (k k' : Fin N) :
    (fitEntryM Kh W c2h k k').time ≤ tFE Ns SK Sc SW := by
  unfold fitEntryM
  set U := SK + Sc + SW + 1 with hU
  refine le_trans (b := Ns * Ns + ((2 * Nat.size Ns + 1) + ((Ns + (2 * U + 1) ^ 2) +
    (2 * U + 1) ^ 2))) ?_ (by unfold tFE; rw [← hU]; omega)
  refine tb (fun a : ℚ => sizeQ a ≤ SK) (read2_le hN _ _ _) (hK k k') fun a ha => ?_
  refine tbT (by show Nat.size N + Nat.size N + 1 ≤ _; have := size_mono hN; omega) fun e => ?_
  refine tb (fun z : ℚ => sizeQ z ≤ Sc + SW + 1)
    ((condM_time_le _ _).trans (tb (fun w : ℚ => sizeQ w ≤ SW) (readF_le hN _ _) (hW k)
      fun w hw => divQ_tle (U := U) (by omega) (by omega)))
    (condM_val_size _ (by
      simp only [val_bind', readF, val_charge, divQ_v]
      exact (sizeQ_div_le _ _).trans (by have := hW k; omega))) fun z hz => ?_
  exact addQ_tle (by omega) (by omega)

/-! ## One level on a sample -/

/-- Size bound of the sample predictions `K b`. -/
def Spf (Ns H h SW St : ℕ) : ℕ := sumSz Ns ((H + 3) + Sb Ns H h SW St)

/-- Time bound of the sample predictions (one point). -/
def tPr (Ns H h SW St : ℕ) : ℕ :=
  Ns * ((Ns * Ns + (Ns + (2 * ((H + 3) + Sb Ns H h SW St) + 1) ^ 2)) +
    (2 * Spf Ns H h SW St + 1) ^ 2)

/-- **Time bound of one level on a sample** (`lvlOnM`), for a sample of `≤ Ns` points with
weights of size `≤ SW`, an input predictor with `≤ Np` points and coefficients of size `≤ Sc`,
`sizeQ τ ≤ St`, `sizeQ θ ≤ Sth`, `sizeQ b₀ ≤ Sb0`. -/
def tLvl (V : Type) [Fintype V] (d H h l m Ns Np Sc SW St Sth Sb0 : ℕ) : ℕ :=
  1 + ((Ns * (Ns + 1) + 1) + (Ns * (d * (tPull V d H h Np Sc + 1) + 2) + 1) +
    (Ns * (tLam d + tEvalF d (SqP Np Sc H) St (SL d) + 1) + 1) +
    (Ns * (Ns * (tKer V d H h + 1) + 2) + 1) + (2 * h) * ((2 * h + 1) * 3 + 3) ^ 2 +
    (Ns * (Ns * (tFE Ns (H + 3) (6 * h + 2) SW + 1) + 2) + 1) + tSolve Ns (sFit H h SW St) +
    (Ns * (tPr Ns H h SW St + 1) + 1) + (Ns + 1) +
    (tLoss Ns SW (Spf Ns H h SW St) (2 * St + 17) +
      tExAcc St Sth (SLoss Ns SW (Spf Ns H h SW St) (2 * St + 17)) +
      tCheck V d H l m Ns SW (SqP Np Sc H + Spf Ns H h SW St) Sb0 St Sth))

theorem predM_size {N Ns : ℕ} (hN : N ≤ Ns) (Kh : Fin N → Fin N → ℚ) (b : Fin N → ℚ)
    {SK S : ℕ} (hK : ∀ k k', sizeQ (Kh k k') ≤ SK) (hb : ∀ k, sizeQ (b k) ≤ S) (k : Fin N) :
    sizeQ (predM Kh b k).val ≤ sumSz Ns (SK + S) := by
  unfold predM
  refine sizeQ_sumF_le _ (fun k' => ?_) hN
  simp only [val_bind', read2_val, readF, val_charge, mulQ_v]
  exact (sizeQ_mul_le _ _).trans (by have := hK k k'; have := hb k'; omega)

theorem predM_time_le {N Ns : ℕ} (hN : N ≤ Ns) (Kh : Fin N → Fin N → ℚ) (b : Fin N → ℚ)
    {SK S : ℕ} (hK : ∀ k k', sizeQ (Kh k k') ≤ SK) (hb : ∀ k, sizeQ (b k) ≤ S) (k : Fin N) :
    (predM Kh b k).time ≤ Ns * ((Ns * Ns + (Ns + (2 * (SK + S) + 1) ^ 2)) +
      (2 * sumSz Ns (SK + S) + 1) ^ 2) := by
  unfold predM
  refine sumF_time_sz _ hN (fun k' => ?_) (fun k' => ?_)
  · refine tb (fun a : ℚ => sizeQ a ≤ SK) (read2_le hN _ _ _) (hK k k') fun a ha => ?_
    refine tb (fun c : ℚ => sizeQ c ≤ S) (readF_le hN _ _) (hb k') fun c hc => ?_
    exact mulQ_tle (by omega) (by omega)
  · simp only [val_bind', read2_val, readF, val_charge, mulQ_v]
    exact (sizeQ_mul_le _ _).trans (by have := hK k k'; have := hb k'; omega)

theorem tabF_time_le' {α : Type} {s Ns : ℕ} (hs : s ≤ Ns) (f : Fin s → TimeM α) {c : ℕ}
    (h : ∀ j, (f j).time ≤ c) : (tabF f).time ≤ Ns * (c + 1) + 1 :=
  (tabF_time_le f h).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _)

theorem tabF2_time_le' {α : Type} {s m Ns Mb : ℕ} (hs : s ≤ Ns) (hm : m ≤ Mb)
    (f : Fin s → Fin m → TimeM α) {c : ℕ} (h : ∀ k k', (f k k').time ≤ c) :
    (tabF fun k => tabF fun k' => f k k').time ≤ Ns * (Mb * (c + 1) + 2) + 1 :=
  (tabF2_time_le f h).trans (Nat.add_le_add_right (Nat.mul_le_mul hs
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _)) _)

theorem lvlOnM_time_le (pp : Par) {t : ℕ} (ht : t ≤ pp.H) (out : List (Word d t × ℚ))
    (unchanged : Bool) (pn : Pred d (t + 1)) {Ns Np Sc SW Sb0 St Sth : ℕ}
    (hN : out.length ≤ Ns) (hW : ∀ p ∈ out, sizeQ p.2 ≤ SW) (hlen : pn.length ≤ Np)
    (hc : ∀ q ∈ pn, sizeQ q.2 ≤ Sc) (hb0 : sizeQ pp.b0 ≤ Sb0) (hτ : sizeQ pp.τ ≤ St)
    (hθ : sizeQ pp.θ ≤ Sth) :
    (lvlOnM P st pp out unchanged pn).time ≤
      tLvl V d pp.H pp.h pp.l pp.m Ns Np Sc SW St Sth Sb0 := by
  unfold lvlOnM
  refine le_trans (b := 1 + ((Ns * (Ns + 1) + 1) +
    ((Ns * (d * (tPull V d pp.H pp.h Np Sc + 1) + 2) + 1) +
    ((Ns * (tLam d + tEvalF d (SqP Np Sc pp.H) St (SL d) + 1) + 1) +
    ((Ns * (Ns * (tKer V d pp.H pp.h + 1) + 2) + 1) + ((2 * pp.h) * ((2 * pp.h + 1) * 3 + 3) ^ 2 +
    ((Ns * (Ns * (tFE Ns (pp.H + 3) (6 * pp.h + 2) SW + 1) + 2) + 1) +
    (tSolve Ns (sFit pp.H pp.h SW St) +
    ((Ns * (tPr Ns pp.H pp.h SW St + 1) + 1) + ((Ns + 1) +
    (tLoss Ns SW (Spf Ns pp.H pp.h SW St) (2 * St + 17) +
      tExAcc St Sth (SLoss Ns SW (Spf Ns pp.H pp.h SW St) (2 * St + 17)) +
      tCheck V d pp.H pp.l pp.m Ns SW (SqP Np Sc pp.H + Spf Ns pp.H pp.h SW St) Sb0 St Sth)))))))))))
    ?_ (by unfold tLvl; omega)
  refine tbT (le_of_eq rfl) fun e => ?_
  cases e
  swap
  · simp only [if_true, time_pure]; omega
  simp only [Bool.false_eq_true, if_false]
  -- the sample table
  refine tb (fun T : Fin out.length → Word d t × ℚ => ∀ k, T k = out[k])
    (tabF_time_le' hN _ (c := Ns) fun k => by
      show (k : ℕ) + 1 ≤ Ns; have := k.isLt; omega)
    (fun k => rfl) fun T hT => ?_
  have hWT : ∀ k, sizeQ (T k).2 ≤ SW := fun k => by rw [hT]; exact hW _ (List.getElem_mem _)
  -- pulls
  refine tb (fun q : Fin out.length → Fin d → ℚ => ∀ k i, sizeQ (q k i) ≤ SqP Np Sc pp.H)
    (tabF2_time_le' hN le_rfl _ (c := tPull V d pp.H pp.h Np Sc) fun k i =>
      pullQM_time_le P st pp.h ht pn (T k).1 i hlen hc)
    (fun k i => by
      simp only [tabF_val', pullQM_val]
      exact sizeQ_pull_le P st pp.h ht pn (T k).1 i hlen hc) fun qT hq => ?_
  -- responses
  refine tb (fun r : Fin out.length → ℚ => ∀ k, sizeQ (r k) ≤ 2 * St + 17)
    (tabF_time_le' hN _ (c := tLam d + tEvalF d (SqP Np Sc pp.H) St (SL d)) fun k =>
      evalFM_time_le d pp.τ (qT k) (hq k) hτ)
    (fun k => by
      simp only [tabF_val', evalFM_val]
      exact (sizeQ_evalFQ_le _ _ _).trans (by omega)) fun rT hr => ?_
  -- the order-`h` kernel
  refine tb (fun K : Fin out.length → Fin out.length → ℚ => ∀ k k', sizeQ (K k k') ≤ pp.H + 3)
    (tabF2_time_le' hN hN _ (c := tKer V d pp.H pp.h) fun k k' =>
      kerEntryM_time_le' P st pp.h ht (T k).1 (T k').1)
    (fun k k' => by
      simp only [tabF_val', kerEntryM_val]
      exact (sizeQ_ker_le P st pp.h (T k).1 (T k').1).trans (by omega)) fun KhT hK => ?_
  -- `2^{-2h}`
  refine tb (fun c : ℚ => sizeQ c ≤ 6 * pp.h + 2) (powQ_half_time pp.h)
    (by rw [powQ_val]; exact sizeQ_c2_le pp.h) fun c2h hc2 => ?_
  -- the fit system
  have hA0 : ∀ k k', sizeQ (fitEntryM KhT (fun k => (T k).2) c2h k k').val ≤
      sFit pp.H pp.h SW St := fun k k' =>
    (fitEntryM_size KhT _ c2h hK hWT hc2 k k').trans (by unfold sFit; omega)
  refine tb (fun A : Fin out.length → Fin out.length → ℚ => ∀ k k', sizeQ (A k k') ≤
      sFit pp.H pp.h SW St)
    (tabF2_time_le' hN hN _ (c := tFE Ns (pp.H + 3) (6 * pp.h + 2) SW) fun k k' =>
      fitEntryM_time_le hN KhT _ c2h hK hWT hc2 k k')
    (fun k k' => by simp only [tabF_val']; exact hA0 k k') fun A hA => ?_
  -- the solve
  have hr' : ∀ k, sizeQ (rT k) ≤ sFit pp.H pp.h SW St := fun k => (hr k).trans (by
    unfold sFit; omega)
  refine tb (fun b : Fin out.length → ℚ => ∀ k, sizeQ (b k) ≤ Sb Ns pp.H pp.h SW St)
    (solveM_time_nb hN A rT hA hr') (by
      rw [solveM_val_fn]
      obtain ⟨D, hD, hDD, hg⟩ := solve_grid hN A rT hA hr'
      intro k
      exact gsz_le_of_grid hD hDD (hg k)) fun b hb => ?_
  -- predictions
  refine tb (fun p : Fin out.length → ℚ => ∀ k, sizeQ (p k) ≤ Spf Ns pp.H pp.h SW St)
    (tabF_time_le' hN _ (c := tPr Ns pp.H pp.h SW St) fun k =>
      predM_time_le hN KhT b hK hb k)
    (fun k => by
      simp only [tabF_val']
      exact predM_size hN KhT b hK hb k) fun pT hp => ?_
  refine tbT (show (charge (List.ofFn fun k => ((T k).1, b k)) (out.length + 1)).time ≤ Ns + 1 by
    rw [time_charge]; omega) fun pr => ?_
  -- the two branches
  cases unchanged
  · simp only [Bool.false_eq_true, if_false]
    refine le_trans (tbT (checkStageM_time_le P st pp ht hN (fun k => (T k).1) (fun k => (T k).2)
      (Alg.xOf qT pT) (Sx := SqP Np Sc pp.H + Spf Ns pp.H pp.h SW St) hWT (fun k i => ?_) hb0
      hτ hθ) fun ok => (le_of_eq (time_pure _))) (by omega)
    unfold Alg.xOf
    split_ifs
    · exact (hq _ _).trans (by omega)
    · exact (hp _).trans (by omega)
  · simp only [if_true]
    refine le_trans (tb (fun L : ℚ => sizeQ L ≤ SLoss Ns SW (Spf Ns pp.H pp.h SW St) (2 * St + 17))
      (lossM_time_le hN _ pT rT hWT hp hr) (lossM_size hN _ pT rT hWT hp hr)
      fun L hL => tbT (exactAcceptQM_time_le hτ hθ hL) fun ok => le_of_eq (time_pure _))
      (by omega)

/-! ## The level-step interface -/

/-- The sample size bound `Ns = M |V| (d + 1)` (also the bound `Np` on predictor points). -/
def NsV (V : Type) [Fintype V] (d : ℕ) (pp : Par) : ℕ := pp.M * (Fintype.card V * (d + 1))

/-- The size bound of the sample weights (grid `M d^H`). -/
def SWV (d : ℕ) (pp : Par) : ℕ := gsz (pp.M * d ^ pp.H) 1

/-- The bound `Dg = Bg` on the common denominator and the coefficients of a predictor. -/
def DgV (V : Type) [Fintype V] (d : ℕ) (pp : Par) : ℕ :=
  solDen (NsV V d pp) (sFit pp.H pp.h (SWV d pp) (sizeQ pp.τ))

/-- **The time bound `TL` of one level step.** -/
def TLv (V : Type) [Fintype V] (d : ℕ) (pp : Par) : ℕ :=
  ∑ t ∈ range (pp.H + 1), tSample V d t pp.l pp.H pp.M +
    tLvl V d pp.H pp.h pp.l pp.m (NsV V d pp) (NsV V d pp) (gsz (DgV V d pp) (DgV V d pp))
      (SWV d pp) (sizeQ pp.τ) (sizeQ pp.θ) (sizeQ pp.b0)

theorem levelOnF_some (pp : Par) {t : ℕ} (out : List (Word d t × ℚ)) (unchanged : Bool)
    (pn : Pred d (t + 1)) {pr : Pred d t} (h : levelOnF P st pp out unchanged pn = some pr) :
    pr = [] ∨ pr = List.ofFn fun k : Fin out.length => (out[k].1,
      Solve.solve out.length (Alg.fitMat (Alg.kerMat P st pp.h fun k => out[k].1)
        (fun k => out[k].2) pp.h) (fun k => evalF d pp.τ fun i => Alg.pullQ P st pp.h pn out[k].1 i)
        k) := by
  unfold levelOnF at h
  dsimp only at h
  split_ifs at h
  · left; exact (Option.some.inj h).symm
  · right; exact (Option.some.inj h).symm
  · right; exact (Option.some.inj h).symm

theorem sample_weight_size (hP : PortInj P) (hd : 0 < d) (pp : Par) (hM : 1 ≤ pp.M) {t : ℕ}
    (ht : t ≤ pp.H) : ∀ p ∈ (Sample.sample P st t pp.l pp.H pp.M).1, sizeQ p.2 ≤ SWV d pp := by
  intro p hp
  have hg := sample_out_grid P hP hd st (t := t) (l := pp.l) (H := pp.H) hM p hp
  have hD : 0 < pp.M * d ^ t := Nat.mul_pos (by omega) (by positivity)
  exact (hg.sizeQ_le hD).trans (gsz_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd ht)) le_rfl)

theorem sample_length_le (pp : Par) (hM : 1 ≤ pp.M) (t : ℕ) :
    (Sample.sample P st t pp.l pp.H pp.M).1.length ≤ NsV V d pp :=
  Sample.length_sampleK_le P st t _ _ hM

/-- **The level step satisfies the interface `LevelSpec`** (HC-cost-pre, `HCTrial.lean`). -/
theorem lvlSpec (hP : PortInj P) (hd : 0 < d) (pp : Par) (hM : 1 ≤ pp.M) :
    LevelSpec P (lvlStepM P) pp (TLv V d pp) (DgV V d pp) (DgV V d pp) (NsV V d pp) where
  val st t pn := lvlStepM_val P st pp t pn
  time st t pn ht hinv := by
    unfold lvlStepM TLv
    rw [time_bind']
    have h1 := sampleM_time_le P hP hd st t pp.l pp.H pp.M hM
    have h2 : tSample V d t pp.l pp.H pp.M ≤ ∑ t ∈ range (pp.H + 1), tSample V d t pp.l pp.H pp.M :=
      Finset.single_le_sum (f := fun t => tSample V d t pp.l pp.H pp.M) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    rw [sampleM_val]
    have h3 := lvlOnM_time_le P st pp (t := t) (by omega) (Sample.sample P st t pp.l pp.H pp.M).1
      (Sample.sample P st t pp.l pp.H pp.M).2 pn (sample_length_le P st pp hM t)
      (sample_weight_size P st hP hd pp hM (by omega)) hinv.1 hinv.sizeQ_le le_rfl le_rfl le_rfl
    omega
  out st t pn pr ht hinv hstep := by
    unfold Alg.levelStep at hstep
    rw [levelOn_eq_F] at hstep
    rcases levelOnF_some P st pp _ _ pn hstep with rfl | rfl
    · exact predInv_nil (one_le_solDen _ _) _ _
    · obtain ⟨D, hD, hDD, hg⟩ := fit_solution_grid P st (t := t) (H := pp.H) (by omega) pp.h pp.τ
        (sample_length_le P st pp hM t) (fun k => (Sample.sample P st t pp.l pp.H pp.M).1[k].1)
        (fun k => (Sample.sample P st t pp.l pp.H pp.M).1[k].2)
        (fun k => sample_weight_size P st hP hd pp hM (by omega) _ (List.getElem_mem _)) le_rfl
        (fun k i => Alg.pullQ P st pp.h pn (Sample.sample P st t pp.l pp.H pp.M).1[k].1 i)
      refine ⟨by rw [List.length_ofFn]; exact sample_length_le P st pp hM t, D, hD, hDD,
        fun q hq => ?_⟩
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
      exact hg k
  den_pos := one_le_solDen _ _

end CriticalCounting.Walks.Cost
