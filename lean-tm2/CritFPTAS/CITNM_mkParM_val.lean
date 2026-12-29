import CritFPTAS.CITNMDefs

/-!
# CN-M1a `mkParM_val` (contact.md §5.9; `CITNMDefs.lean:555` mirrors `CITNDefs.lean:409`)

Obligation `contactasm`, node CN-M1a. Target statement: the parameter-record half of CN-M1
`citNM_val` (`CITNMNodes.lean:25`): `(mkParM p n h η).val = mkPar p n h η`
(`mkParM` at `CITNMDefs.lean:555`, mirroring `mkPar` at `CITNDefs.lean:409`).

**Performance note (the reason for this file, see `CITNM_citNM_val.lean`'s docstring and its
`mkParM_val` comment, 2026-12-25).** The direct one-shot proof — one `simp only` unfolding
`mkParM`, `mkPar`, `Xb`, `thQ`, `Jc`, `Bc`, `dlt`, `rho`, `zetaG`, `zetaC`, `Mcen`, `zetaA`, `MA1`
together — elaborates correctly but fails the 6 GB `leanq` kernel-typecheck cap: `mkParM`'s
bound variable `X` (and, downstream, `J`, `B`, `δ`) is used **more than once** (`X` in both
`castQ X` and `addN X 1`; `B`, `δ` again inside `Mcen`/`zetaA`/`MA1`'s own formulas), and a single
`simp` pass that unfolds everything at once has no way to keep these as one shared subterm: each
reuse site gets its own independently-expanded copy of `Bc p X`/`dlt p X`, and the copies
compound multiplicatively through the squarings inside `Mcen`/`zetaA`/`MA1`.

**Fix.** Split `mkParM`'s `let`-chain (`CITNMDefs.lean:556-621`) at the four points where a bound
value is reused — after `X` (reused in `castQ X`/`addN X 1`), after `(θ, J, B, δ)` (reused inside
`Mcen`/`zetaA`/`MA1`), and separate the "easy" tail (`ρ, ζG, ζ, hq1`, no repeated use beyond a
single self-multiplication) from the "hard" tail (`Mc, MA1`, which squares `δ²/m₃` and
`hq₁/ζ_A` once each) — into four private helper `TimeM` definitions below (`mkX`, `mkJBD`,
`mkEasy`, `mkMcMA1`), each proved against its own small, non-reused `let`-chain. The main
theorem then relates `mkParM`'s body to the composition of these four helpers by **one** cheap
structural fact (`step1`, true by `rfl`, since `.val` of a `TimeM` bind-chain does not depend on
how the chain is grouped into sub-computations, only on the sequence of primitive calls) and
folds each
helper's result into its small, opaque CIT-N-side name (`Xb n h η`, `thQ p`, `Jc p X`, `Bc p X`,
`dlt p X`, …) **before** that result is consumed a second time, so no duplicated copy of a
multi-step raw arithmetic expression ever appears in the final proof term — only duplicated
copies of already-small, opaque `CritFPTAS.CITN.*` applications, which is cheap. `Mcen`, `zetaA`,
`CritFPTAS.CITN.MA1` are unfolded **once each**, at the very end, applied to the already-folded
`J, B, δ`, never to the raw expanded arithmetic.

**Reuse used:** `addN_val'`/`subN_val'`/`mulN_val'`/`castQ_val'`/`ceilQ_val'`/`clog2_val'`/
`divQ_val'`/`addQ_val'`/`mulQ_val'`/`subQ_val'` and `clog2_succ_log2`, restated here as private
lemmas (they are *not* importable: `CITNM_citNM_val.lean`, which states them, is owned by a
parallel workstream and this node may not edit or depend on its compiled state; the move of
those helpers *out of* that file into a shared location is for the coordinator's integration
round, per the node's hint). Root primitives `divQ_val`, `addQ_val`, `subQ_val`, `mulQ_val`,
`powQ_val`, `val_bind`, `val_pure` (`CriticalCounting.Ising.Cost.TimeM`,
`CriticalCounting.Walks.Cost.IsingBase`) are imported, not restated. Negative search: no existing
`mkX`/`mkJBD`/`mkEasy`/`mkMcMA1`-shaped split lemma, and no `mkParM_val` proof, anywhere in
`CritFPTAS` or in `CriticalCounting`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.KEnum CritFPTAS.CITN

/-! ## Restated `rfl` primitives (private copies; see the file docstring) -/

private theorem addN_val' (a b : ℕ) : (addN a b).val = a + b := rfl
private theorem subN_val' (a b : ℕ) : (subN a b).val = a - b := rfl
private theorem mulN_val' (a b : ℕ) : (mulN a b).val = a * b := rfl
private theorem castQ_val' (a : ℕ) : (castQ a).val = (a : ℚ) := rfl
private theorem ceilQ_val' (x : ℚ) : (ceilQ x).val = ⌈x⌉₊ := rfl
private theorem clog2_val' (a : ℕ) : (clog2 a).val = Nat.clog 2 a := rfl
private theorem divQ_val' (a b : ℚ) : (divQ a b).val = a / b := rfl
private theorem addQ_val' (a b : ℚ) : (addQ a b).val = a + b := rfl
private theorem mulQ_val' (a b : ℚ) : (mulQ a b).val = a * b := rfl
private theorem subQ_val' (a b : ℚ) : (subQ a b).val = a - b := rfl

/-- `Nat.clog 2 (m+1) = Nat.log 2 m + 1` for `m ≠ 0`; restated from `CITNM_citNM_val.lean`
(that file is not importable, see above). -/
private theorem clog2_succ_log2 (m : ℕ) (hm : m ≠ 0) : Nat.clog 2 (m + 1) = Nat.log 2 m + 1 := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (b := 2) (by decide)]
    have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) m
    omega
  · by_contra hc
    have h1 : Nat.clog 2 (m + 1) ≤ Nat.log 2 m := by omega
    rw [Nat.clog_le_iff_le_pow (b := 2) (by decide)] at h1
    have h2 := Nat.pow_log_le_self 2 hm
    omega

/-! ## The four segments of `mkParM`'s `let`-chain -/

/-- Segment 1 (`CITNMDefs.lean:557-565`): the bound `X`. Every local here (`ie,…,a2`) is used
exactly once, so a single `simp` pass is safe. -/
private def mkX (n h : ℕ) (η : ℚ) : TimeM ℕ := do
  let ie ← divQ 1 η
  let ce ← ceilQ ie
  let ce1 ← addN ce 1
  let n2 ← addN n 2
  let n22 ← mulN n2 n2
  let a1 ← mulN 64 n22
  let h1 ← addN h 1
  let a2 ← mulN a1 h1
  mulN a2 ce1

private theorem mkX_val (n h : ℕ) (η : ℚ) : (mkX n h η).val = Xb n h η := by
  unfold mkX Xb
  simp only [val_bind, divQ_val', ceilQ_val', addN_val', mulN_val', one_div]
  ring

/-- Segment 2 (`CITNMDefs.lean:566-586`), given the (now opaque) `X`: `(θ, J, B, δ)`. `X` is a
free parameter here (not a multi-step expression), so referencing it twice (`castQ X`,
`addN X 1`) is cheap; `θ`, `J` are each used once more below. -/
private def mkJBD (p : Prec) (X : ℕ) : TimeM (ℚ × ℕ × ℚ × ℚ) := do
  let Xq ← castQ X
  let kq ← castQ p.kθ
  let kq1 ← addQ kq 1
  let θ ← divQ 1 kq1
  let X1 ← addN X 1
  let cl ← clog2 X1
  let lg ← subN cl 1
  let lg1 ← addN lg 1
  let kθ1 ← addN p.kθ 1
  let kp4 ← mulN 4 p.kp
  let e1 ← addN kp4 p.kθ
  let e2 ← addN e1 9
  let j1 ← mulN kθ1 e2
  let J ← mulN j1 lg1
  let tb ← addQ 1 θ
  let B ← powQ tb J
  let kp2 ← mulN 2 p.kp
  let ed ← addN kp2 4
  let Xd ← powQ Xq ed
  let δ ← divQ 1 Xd
  pure (θ, J, B, δ)

private theorem mkJBD_val (p : Prec) (X : ℕ) (hX : X ≠ 0) :
    (mkJBD p X).val = (thQ p, Jc p X, Bc p X, dlt p X) := by
  unfold mkJBD
  simp only [val_bind, val_pure, castQ_val', addQ_val', divQ_val', addN_val', clog2_val',
    subN_val', mulN_val', powQ_val]
  rw [clog2_succ_log2 X hX, Nat.add_sub_cancel]
  rfl

/-- Segment 3a (`CITNMDefs.lean:587-600`), given `X` and `δ`: the "easy" tail `(ρ, ζ_G, ζ, hq1)`
(no reuse beyond the single self-multiplication `δ*δ`). Stated with `δ` generic (not yet folded
into `dlt p X`) so `ζ_G`'s slot stays `δ^2/(24*X^(kθ+kp+2))`; the caller folds `δ := dlt p X`
afterwards, at which point this slot *is* `zetaG p X` by `zetaG`'s own definition. -/
private def mkEasy (p : Prec) (h X : ℕ) (δ : ℚ) : TimeM (ℚ × ℚ × ℚ × ℚ) := do
  let Xq ← castQ X
  let er1 ← addN p.kθ p.kp
  let er ← addN er1 2
  let Xr ← powQ Xq er
  let r6 ← mulQ 6 Xr
  let ρ ← divQ 1 r6
  let δ2 ← mulQ δ δ
  let r24 ← mulQ 24 Xr
  let ζG ← divQ δ2 r24
  let ζ ← divQ 1 Xq
  let hq ← castQ h
  let hq1 ← addQ hq 1
  pure (ρ, ζG, ζ, hq1)

private theorem mkEasy_val (p : Prec) (h X : ℕ) (δ : ℚ) :
    (mkEasy p h X δ).val =
      (rho p X, δ ^ 2 / (24 * (X : ℚ) ^ (p.kθ + p.kp + 2)), zetaC X, (h : ℚ) + 1) := by
  unfold mkEasy rho zetaC
  simp only [val_bind, val_pure, castQ_val', addN_val', powQ_val, mulQ_val', divQ_val',
    addQ_val', Prod.mk.injEq]
  exact ⟨trivial, by ring, trivial⟩

/-- Segment 3b (`CITNMDefs.lean:601-621`), given `h, J, B, δ`: the "hard" tail `(Mc, M_{A1})`.
Stated with `J, B, δ` generic (not yet folded into `Jc p X`/`Bc p X`/`dlt p X`): the caller folds
them afterwards, at which point `Mcen`/`CritFPTAS.CITN.MA1`, unfolded once, match these raw
formulas exactly. -/
private def mkMcMA1 (h J : ℕ) (B δ : ℚ) : TimeM (ℕ × ℕ) := do
  let hq ← castQ h
  let hq1 ← addQ hq 1
  let Jq ← castQ J
  let Jq1 ← addQ Jq 1
  let m1 ← mulQ 8 hq1
  let m2 ← mulQ m1 Jq1
  let B4 ← powQ B 4
  let m3 ← mulQ m2 B4
  let δ2 ← mulQ δ δ
  let m4 ← divQ m3 δ2
  let m5 ← mulQ m4 m4
  let mc0 ← ceilQ m5
  let Mc ← addN mc0 1
  let za1 ← divQ δ2 m3
  let za2 ← mulQ za1 za1
  let ζA ← divQ za2 48
  let a3 ← divQ hq1 ζA
  let a4 ← mulQ a3 a3
  let ma0 ← ceilQ a4
  let MA1 ← addN ma0 1
  pure (Mc, MA1)

private theorem mkMcMA1_val (h J : ℕ) (B δ : ℚ) :
    (mkMcMA1 h J B δ).val =
      (⌈(8 * ((h : ℚ) + 1) * ((J : ℚ) + 1) * B ^ 4 / δ ^ 2) ^ 2⌉₊ + 1,
       ⌈(((h : ℚ) + 1) /
            ((δ ^ 2 / (8 * ((h : ℚ) + 1) * ((J : ℚ) + 1) * B ^ 4)) ^ 2 / 48)) ^ 2⌉₊ + 1) := by
  unfold mkMcMA1
  simp only [val_bind, val_pure, castQ_val', addQ_val', mulQ_val', powQ_val, divQ_val',
    ceilQ_val', addN_val', Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · congr 2
    ring
  · congr 2
    ring

/-! ## Assembly -/

/-- **CN-M1a `mkParM_val`** (contact.md §5.9; `CITNMDefs.lean:555` mirrors `CITNDefs.lean:409`):
the parameter-record half of `citNM_val`. -/
theorem mkParM_val (p : Prec) (n h : ℕ) (η : ℚ) : (mkParM p n h η).val = mkPar p n h η := by
  have hX0 : Xb n h η ≠ 0 := by unfold Xb; positivity
  have step1 : (mkParM p n h η).val =
      (mkX n h η >>= fun X =>
        mkJBD p X >>= fun θJBδ =>
          mkEasy p h X θJBδ.2.2.2 >>= fun ρζGζhq1 =>
            mkMcMA1 h θJBδ.2.1 θJBδ.2.2.1 θJBδ.2.2.2 >>= fun Mcma1 =>
              (pure (⟨θJBδ.1, θJBδ.2.1, θJBδ.2.2.1, θJBδ.2.2.2, ρζGζhq1.1, ρζGζhq1.2.1,
                ρζGζhq1.2.2.1, Mcma1.1, Mcma1.2, ρζGζhq1.2.2.2⟩ : Par))).val := rfl
  rw [step1]
  simp only [val_bind, val_pure, mkX_val, mkJBD_val p (Xb n h η) hX0, mkEasy_val,
    mkMcMA1_val]
  dsimp only [mkPar]
  congr 1

end CritFPTAS.CITNM
