import CritFPTAS.CITNMN_time_le
import CritFPTAS.CITNM_mkParM_time_le
import CritFPTAS.CITNM_citNPM_time_at
import CritFPTAS.CITNM_citKsM_time_tab
import CritFPTAS.CITNM_cx_H_core
import CritFPTAS.CITNM_cx2_prices

/-!
# CN-M2 `citNM_time_le` (v1, statement-review round 1, 2026-12-25)

Node of obligation `contactasm` (CONTACTASM-design.md §4, §8). Frozen statement verbatim from
`CritFPTAS.CITNMNodes.citNM_time_le` (`lean/CritFPTAS/CITNMNodes.lean:35`, v1: base
`(N + 1) ^ 𝔗.k` in place of the v0 bare `N`, CITN-design.md §8/S3, counterexample recorded in the
frozen v0 copy's docstring). May assume CN-M1 `citNM_val` (not needed below: the statement is
about `.time`, which does not go through `citNM_val`).

## Status (2026-12-25, `claude-citnm`): node open, reduced

Proved below (standard axioms): `citNM_time_le_of_citNPM` (the frozen type from `H_citNPM` alone,
since `H_mkParM` is now `mkParM_time_le`, `CITNM_mkParM_time_le.lean`) and
`citNM_time_le_of_cuts_core` (the frozen type from three bounds at `q = mkPar`: cuts and width,
key lists linear in `ceK`, cores at the actual cut list; via `citNPM_time_of`,
`CITNM_citNPM_time_at.lean`), and `citNM_time_le_of_cw_core` (the key-list bound discharged by
`citKsM_time_tab`). Open: `H_cw` (cut data and width at `mkPar`: herding `centresM`, Gram
`gArrM`, whitening `whitenM`) and `H_core` (cores at the actual cut list; `M_{A3}` grows with
`wNorm`, so an analytic bound `‖W‖ ≲ 1/δ` on the whitening matrices is needed). The analysis
below is the earlier round's (kept for the record).

## Earlier status: **node open; no proof below (`sorry`)**. What is missing, precisely.

`citNM` (`CITNMDefs.lean:646`) is `mkParM p n h η >>= citNPM n ceK P 𝔗 sE lawM`. `citNPM`
(`:630`) calls, for `t : Fin h`: `citKsM n ceK P sE t` (which dedups
`KEnum2.effKeysAtListM P n sE t` at price `ceK`, `:496`), then for every key the core table
`coreM` (`:504`, which reads two `cutAtM` cut-data records built by `citCutsM`/`cutSM`/`centresM`
(`hRunM` recursion of depth `s ≤ h`, each step calling `hStepM`, `hPoolM`, `hGramM`, `gEntM`,
`engCM`/`EngA.engAM` and the LDL/whitening bracket `whitenM`, `:237`–`:367`) and sums `MA3M`/`NrM`
many `gamTM` terms, each an `engCM` call plus a `lawProdM` call through the honest law callback).
A full proof needs, in dependency order:

1. **`hRunM`/`centresM` time bound** (recursion on `r : ℕ` with step `hStepM`): by induction on
   `r`, each step bounded via `EngA.engAM`'s own time lemma (reused; see `EngA.engAM_time_le` —
   search below) composed with `hGramM`/`gEntM`'s own `engCM` calls and the LDLᵀ/whitening bracket
   `KLA.ldlQM_time_le`, `KLA.invQM_time_le`, `KLA.sqrtLoRelM_time_le` (the cost pattern of
   `LOPerc.lmoPercM_time_le_kla`, `lopercFinal.lean:962`, reused as the hint for *shape*, not
   literally applicable since `whitenM` here mirrors `CITN.whitenArr` on the Gram matrix of
   centres, not `lmoPercM`'s own object). This gives a bound on `(centresM …).time` and on
   `cs.length`, `wNorm` in terms of `n`, `h`, the parameters `q : Par` (`θ,J,B,δ,ρ,ζG,ζ,Mc,MA1`),
   which are themselves bounded via `mkParM`'s own chain (step 5 below).
2. **`citKsM`/`KEnum2.effKeysAtListM` time bound**: reuse `CritFPTAS.KEnum2.effKeysAtListM_time_le`
   (`KEnum2Final.lean:187`) verbatim — this is exactly the source of the `(N + 1) ^ 𝔗.k`-shaped
   term fixed in this round's statement review (its bound is `Fintype.card V * N ^ 𝔗.k *
   qEff d ^ (𝔗.k * m) + …`; the frozen target folds the `qEff`/`m` factor into the opaque
   `tabW d K Ns mm B` term via `TabBound`, so this node must also show `citKsM`'s cost is
   `≤ (Fintype.card V + tabW d K Ns mm B + (N+1) ^ 𝔗.k + 2) ^ C'` for some `C'` from `TabBound`'s
   witnesses `K, Ns, mm, B` — i.e. bound `qEff d ^ (𝔗.k * m)` by `tabW`, which needs `m ≤` (a
   function of `K, Ns, mm, B`) from `TabBound`'s definition (`AlgTSpec.lean:333`, `:338`); this is
   the same transfer already done by the CIT-N root cost lemmas for `citN` itself (reused pattern,
   not found verbatim for the *mirror*: negative search, no `citNM`-specific or `effKeysAtListM`
   to `tabW` bridge exists yet in `KEnum2Final.lean`/`AlgTCost.lean`).
3. **`coreM`/`gamTM`/`lawProdM` time bound**: `gamTM` makes one `engCM` call (bounded as in step 1)
   and one `lawProdM` call; `lawProdM` loops over `Fin 𝔗.k` with the **honest** callback `lawM`
   (`LawHonest 𝔗 lawM cL` gives `(lawM i j p c ℓ T).time ≤ cL` for every call, `CITNMDefs.lean:52`)
   plus list/`getL`/`mapL`/`foldlL` overhead linear in `𝔗.k` and the report length (bounded by `N`
   via the `sE.L`-length hypothesis, `CITN-design.md §12.1 S3`); this is the "law costs enter only
   through the honest callback at price `cL`" clause of the task hint.
4. **`citNPM` assembly**: `flatMapL` over `h` layers, each `citKsM` plus, per key, `coreM`; needs
   the number of keys per layer bounded (from `TabBound`, as step 2) and the core width `r =
   widthOfM …` bounded (from step 1, via `cutSM`'s `cs.length`).
5. **`mkParM` time bound**: a closed chain of ~30 `TimeM` primitives (`divQ`, `ceilQ`, `addN`,
   `mulN`, `castQ`, `addQ`, `clog2`, `subN`, `powQ`) with no recursion on `V`; the size of the
   intermediate rationals (`X`, `θ`, `J`, `B`, `δ`, `ρ`, `ζ_G`, `ζ`, `M_c`, `M_{A1}`) grows through
   `powQ`'s own `sizeQ` (`TimeM.lean:320`, `powQ_time : (powQ x n).time ≤ n * ((n+1)*sizeQ x+3)^2`),
   so this needs an explicit induction computing `sizeQ` bounds for `X, θ, J, B, …` in terms of
   `n, h, sizeQ η, ⌈η⁻¹⌉₊, p.kθ, p.kp` before bounding `.time`; the final exponent `C` in `∃ C, ∀
   kc ceK cL N …` is allowed to depend on `kθ, kp` (they are bound **before** `∃ C`), which absorbs
   the `J`-sized exponents of `powQ x J` (`B = (1+θ)^J`) into the exponent `C` rather than the base.
6. **Final assembly**: `(citNM …).time = (mkParM p n h η).time + (citNPM … q h).time` after
   substituting `q`; combine steps 1–5 and the `LawHonest`/`ceK`-price factor `(ceK + 1)` (task
   hint: as `LOPerc.lmoPercM_time_le_kla`'s own `(ce + 1) * (…)^C` shape, reused for *shape only*)
   into the single `(ceK+1) * (Fintype.card V + tabW d K Ns mm B + (N+1)^𝔗.k + h + sizeQ η +
   ⌈η⁻¹⌉₊ + cL + 2) ^ C`.

**Reuse searched (exact names), none found as a ready-made bridge for steps 1, 3, 5, 6 above:**
`EngA.engAM_time_le` (searched `grep -rn "engAM_time_le"` over `lean/CritFPTAS`: present for
`EngA.avoidM`/`EngA.hitM`-style callers elsewhere, but no single closed-form time bound for
`engAM` itself keyed only by the automaton's state/letter prices was found attached to this
mirror's callback shapes `cNextM`/`cArrM`/`cErsM`/`cWtM`); no `mkParM_time_le`/`centresM_time_le`/
`gamTM_time_le`/`lawProdM_time_le` exists anywhere in `CritFPTAS` or `CriticalCounting`
(negative search, `grep -rn` for each name, empty). `effKeysAtListM_time_le`
(`KEnum2Final.lean:187`) is reused verbatim for step 2's leaf bound; `LawHonest` (`CITNMDefs.lean:52`)
is reused verbatim for step 3's leaf bound; `powQ_time` (`TimeM.lean:331`) is reused verbatim for
step 5's leaf bound. None of these closes the gap alone; the assembly (steps 1, 3, 4, 6) is new
and unproved.

This file therefore states the frozen target with `sorry` and no helper lemmas: every helper
above needs its own name, statement and proof (each itself a multi-step induction), none of which
exists yet, so a partial helper here would not reduce the `sorry` count in a verifiable way without
first fixing the six statements above — left to a further round once steps 1–3 have their own
proved names (candidates: `centresM_time_le`, `citKsM_time_le`, `coreM_time_le`, `mkParM_time_le`,
`citNPM_time_le`, assembled here).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM

open CriticalCounting.Ising.Cost (sizeQ TimeM)
open CritFPTAS.KEnum CritFPTAS.CITN

variable {d : ℕ}

/-- **CN-M2 from `H_citNPM`**: `H_mkParM` of `NT.citNM_time_le_of_parts` (`CITNMN_time_le.lean`)
is `mkParM_time_le`. -/
theorem citNM_time_le_of_citNPM
    (H_citNPM : ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc ceK cL N : ℕ) (V : Type) [Fintype V]
      [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
      (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (h : ℕ) (η : ℚ)
      (K Ns mm B : ℕ), 0 < η → LawHonest 𝔗 lawM cL →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
        (citNPM (Fintype.card V) ceK P 𝔗 sE lawM (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η)
          h).time ≤
          (ceK + 1) *
            (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL +
              2) ^ C) :
    ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc ceK cL N : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (h : ℕ) (η : ℚ)
    (K Ns mm B : ℕ), 0 < η → LawHonest 𝔗 lawM cL →
    (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
      (citNM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK P 𝔗 sE lawM h η).time ≤
        (ceK + 1) *
          (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C :=
  NT.citNM_time_le_of_parts mkParM_time_le H_citNPM

/-- Packing `(h + 1) (T + 3)³` with `T = S ^ M`, `h + 1 ≤ S`, `2 ≤ S`, into `S ^ (3 M + 7)`. -/
theorem pack_citNPM {S h M : ℕ} (hS : 2 ≤ S) (hh : h + 1 ≤ S) :
    (h + 1) * (S ^ M + 3) ^ 3 ≤ S ^ (3 * M + 7) := by
  have h1 : 1 ≤ S ^ M := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ S ^ 2 := by nlinarith
  have h2 : S ^ M + 3 ≤ S ^ (M + 2) := by
    rw [pow_add]; nlinarith
  calc (h + 1) * (S ^ M + 3) ^ 3 ≤ S * (S ^ (M + 2)) ^ 3 :=
        Nat.mul_le_mul hh (Nat.pow_le_pow_left h2 3)
    _ = S ^ (3 * M + 7) := by ring

/-- **CN-M2 from bounds at `mkPar`**: the cuts and the width (`H_cw`), the key lists at price
linear in `ceK` (`H_ks`), and the cores at the actual cut list (`H_core`). -/
theorem citNM_time_le_of_cuts_core
    (H_cw : ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (h : ℕ) (η : ℚ), 0 < η →
        (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).time ≤
          (Fintype.card V + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ C ∧
        (widthOfM P (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).val h).time ≤
          (Fintype.card V + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ C ∧
        (widthOfM P (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).val h).val ≤
          (Fintype.card V + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ C)
    (H_ks : ∃ C : ℕ, ∀ (ceK N : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (h K Ns mm B : ℕ),
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B → ∀ t : Fin h,
        (citKsM (Fintype.card V) ceK P sE t.val).time ≤
          (ceK + 1) * (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + 2) ^ C ∧
        (citKsM (Fintype.card V) ceK P sE t.val).val.length ≤
          (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + 2) ^ C)
    (H_core : ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc ceK cL N : ℕ) (V : Type) [Fintype V]
      [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
      (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (h : ℕ) (η : ℚ)
      (K Ns mm B : ℕ), 0 < η → LawHonest 𝔗 lawM cL →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
      ∀ t : Fin h, ∀ κ ∈ (citKsM (Fintype.card V) ceK P sE t.val).val,
        (coreM P lawM (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h
          (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).val
          (widthOfM P (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).val h).val t.val
          (citKsM (Fintype.card V) ceK P sE t.val).val.length κ).time ≤
          (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2)
            ^ C) :
    ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc ceK cL N : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (h : ℕ) (η : ℚ)
    (K Ns mm B : ℕ), 0 < η → LawHonest 𝔗 lawM cL →
    (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
      (citNM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK P 𝔗 sE lawM h η).time ≤
        (ceK + 1) *
          (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C := by
  refine citNM_time_le_of_citNPM fun kθ kp => ?_
  obtain ⟨C1, h1⟩ := H_cw kθ kp
  obtain ⟨C2, h2⟩ := H_ks
  obtain ⟨C3, h3⟩ := H_core kθ kp
  refine ⟨3 * (C1 + C2 + C3) + 7, ?_⟩
  intro kc ceK cL N V _ _ P 𝔗 sE lawM h η K Ns mm B hη hL hN hT
  set S := Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2
    with hS
  have hS2 : 2 ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  set M := C1 + C2 + C3 with hM
  have hup : ∀ {a C : ℕ}, a ≤ S → C ≤ M → a ^ C ≤ S ^ M := fun ha hC =>
    (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right hS1 hC)
  obtain ⟨c1, c2, c3⟩ := h1 kc V P h η hη
  have hb1 : Fintype.card V + h + sizeQ η + ⌈η⁻¹⌉₊ + 2 ≤ S := by omega
  have hb2 : Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + 2 ≤ S := by omega
  have hco := h3 kc ceK cL N V P 𝔗 sE lawM h η K Ns mm B hη hL hN hT
  refine (citNPM_time_of (Fintype.card V) ceK P 𝔗 sE lawM _ h (S ^ M)
    (c1.trans (hup hb1 (by omega))) (c2.trans (hup hb1 (by omega)))
    (c3.trans (hup hb1 (by omega))) (fun t => ?_) (fun t κ hκ => ?_)).trans ?_
  · obtain ⟨k1, k2⟩ := h2 ceK N V P 𝔗 sE h K Ns mm B hN hT t
    exact ⟨k1.trans (Nat.mul_le_mul_left _ (hup hb2 (by omega))), k2.trans (hup hb2 (by omega))⟩
  · exact (hco t κ hκ).trans (hup le_rfl (by omega))
  · exact Nat.mul_le_mul_left _ (pack_citNPM hS2 (by omega))

/-- **CN-M2 from the cuts and the cores at `mkPar`**: `H_ks` is `citKsM_time_tab`
(`CITNM_citKsM_time_tab.lean`). -/
theorem citNM_time_le_of_cw_core
    (H_cw : ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (h : ℕ) (η : ℚ), 0 < η →
        (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).time ≤
          (Fintype.card V + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ C ∧
        (widthOfM P (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).val h).time ≤
          (Fintype.card V + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ C ∧
        (widthOfM P (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).val h).val ≤
          (Fintype.card V + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ C)
    (H_core : ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc ceK cL N : ℕ) (V : Type) [Fintype V]
      [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
      (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (h : ℕ) (η : ℚ)
      (K Ns mm B : ℕ), 0 < η → LawHonest 𝔗 lawM cL →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
      ∀ t : Fin h, ∀ κ ∈ (citKsM (Fintype.card V) ceK P sE t.val).val,
        (coreM P lawM (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h
          (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).val
          (widthOfM P (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).val h).val t.val
          (citKsM (Fintype.card V) ceK P sE t.val).val.length κ).time ≤
          (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2)
            ^ C) :
    ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc ceK cL N : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (h : ℕ) (η : ℚ)
    (K Ns mm B : ℕ), 0 < η → LawHonest 𝔗 lawM cL →
    (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
      (citNM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK P 𝔗 sE lawM h η).time ≤
        (ceK + 1) *
          (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C :=
  citNM_time_le_of_cuts_core H_cw (citKsM_time_tab d) H_core

/-- **CN-M2 `citNM_time_le`** (COMPUTABLE-SIMPLIFIED.md:579 "`citNM_time_le`"; contact.md §5.9
polynomial time of degree `O(C_θ)`; CITN-design.md §12.1 S3, the bound `N` on the enumeration's
list lengths). **v1** (statement review, round 1, 2026-12-25): the base now carries
`(N + 1) ^ 𝔗.k` in place of the bare `N`, matching the `N ^ 𝔗.k` term of the root
`KEnum2.effKeysAtListM_time_le` (dropped by CITN-design.md §8/S3 in the v0 wording). **Open**: see
the module docstring above for the precise six-step gap.
**Closed 2026-12-25 ~23:10 (coordinator):** `citNM_time_le_of_cw_core` applied to the Codex
producers `cx2.H_cw_proof` (`CITNM_cx2_prices.lean:694`) and `cx.H_core_proof`
(`CITNM_cx_H_core.lean:19`). -/
theorem citNM_time_le : ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc ceK cL N : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (h : ℕ) (η : ℚ)
    (K Ns mm B : ℕ), 0 < η → LawHonest 𝔗 lawM cL →
    (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
      (citNM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK P 𝔗 sE lawM h η).time ≤
        (ceK + 1) *
          (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C
        :=
  citNM_time_le_of_cw_core cx2.H_cw_proof cx.H_core_proof

/-- Node-proof alias of the frozen CN-M2 `citNM_time_le` (`CITNMNodes.lean:42`). -/
theorem citNM_time_le_proof : ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc ceK cL N : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (h : ℕ) (η : ℚ)
    (K Ns mm B : ℕ), 0 < η → LawHonest 𝔗 lawM cL →
    (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
      (citNM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK P 𝔗 sE lawM h η).time ≤
        (ceK + 1) *
          (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C :=
  citNM_time_le

end CritFPTAS.CITNM
