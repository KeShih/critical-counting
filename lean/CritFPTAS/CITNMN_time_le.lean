import CritFPTAS.CITNMN_val

/-!
# CN-M2 `citNM_time_le`: proved layer and reduction (node open)

Node CN-M2 (v1) of line `contactasm` (frozen statement `CITNMNodes.lean:42`, design log
`reports/CONTACTASM-design.md` §8, §13). Namespace `CritFPTAS.CITNM.NT`. Proved here, with
standard axioms only:

* the uniform cost of one automaton move, `cStepM_time_le` (declared price `cStepT`), and of the
  four Engine-A callbacks `cNextM … cWtM` (`CITNMDefs.lean:104`–`149`);
* `cHonestT`: the callbacks are honest at the explicit price `nL d + cStepT + cF`;
* `engCM_time_le`: Engine A on any counter instance, via the root `EngA.engAM_time_le`;
* `citNM_time_le_of_parts`: the frozen CN-M2 shape from a time bound for `mkParM` and one for
  `citNPM` at the record `mkPar` (`citNM = mkParM >>= citNPM`, with CN-M1's `mkParM_val`).

Open (not proved, so there is no `citNM_time_le_proof` in this file): the two hypotheses of
`citNM_time_le_of_parts`. `H_mkParM` is a fixed chain of about 45 charged primitives; it needs
size bounds for `X, θ, J, B, δ, ρ, ζ_G, M_c, M_A1` (degree analysis in `CITNM_mkParM_time_le.lean`).
`H_citNPM` needs the herding, cut-data and core costs: record counts (`citN_size_centres_le`),
mass grids, Engine-A validity of the counter instances (`Inst.Valid`, final weights on a grid),
LDLᵀ/inverse/square-root bit bounds, and an analytic bound on the whitening matrices. `M_A3`
(`CITNMDefs.lean:470`) grows with `wNorm`, which bit sizes alone bound only by `2^poly`. The bound
`‖W‖ ≲ 1/δ` must come from the Gram accuracy at `mkPar` (`CITN.N.cuts_nc_posDef`,
`ldlQ_posDef`, `ldlQ_sound` give `S ≥ (δ² − ζ_G)·I` and `W S Wᵀ = D̂ D D̂ ≤ I`).
A bound for `citNPM` at an arbitrary record `q : Par` would be false, because `M_c` and the
sample sizes enter by value. That is why `H_citNPM` is stated at `mkPar`.

Reused: `EngA.engAM_time_le`, `TimeM.time_bind`, `size_le_self`, `filterL_time_le`,
`flatMapL_time_le`, `findL_time_le`, `anyL_time_le`, `slotM_time`, `memSM_time`, `mkParM_val`,
and the value lemmas of `CITNMN_val.lean`. Negative searches (grep over `CritFPTAS` and
`CriticalCounting`) found no `cStepM_time_le`, no `engCM_time_le`, and no proved `mkParM_time_le`
or `citNPM_time_le` at `mkPar`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CritFPTAS.CITNM.NT

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN CritFPTAS.CITNM

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

theorem sizeN_le (n : ℕ) : sizeN n ≤ n := size_le_self n

theorem capIncM_time_le {J : ℕ} (a : Fin (J + 2)) (b : Bool) : (capIncM a b).time ≤ 4 * J + 8 := by
  cases b with
  | false => simp [capIncM]
  | true =>
    simp only [capIncM, Costfix.checkedM_eq, if_true, time_bind, addN, leN, time_charge, val_charge, time_pure]
    have h1 := sizeN_le a.val
    have h2 := sizeN_le 1
    have h3 := sizeN_le (a.val + 1)
    have h4 := sizeN_le (J + 1)
    have := a.isLt
    by_cases hc : a.val + 1 ≤ J + 1
    · erw [dif_pos hc, time_pure]
      omega
    · erw [dif_neg hc, time_pure]
      omega

theorem length_earlierL_le (P : DirectedProblem V d) (p : Option V) (c : V) (ℓ : Letter d) :
    (earlierL P p c ℓ).length ≤ d := by
  unfold earlierL
  exact (List.length_filterMap_le _ _).trans ((List.length_filter_le _ _).trans
    (List.length_finRange).le)

theorem earlierLM_time_le (P : DirectedProblem V d) (p : Option V) (c : V) (ℓ : Letter d) :
    (earlierLM P p c ℓ).time ≤ d * (2 * d + gT V d + 3) + 2 := by
  have key : ∀ (js : List (Fin d)) (f : Fin d → TimeM (List V)), (∀ j, (f j).time ≤ gT V d) →
      js.length ≤ d → (flatMapL f js).time ≤ d * (gT V d + 1) + 1 := fun js f hf hjs =>
    (flatMapL_time_le f hf js).trans (by nlinarith)
  unfold earlierLM
  rw [time_bind]
  refine le_trans (Nat.add_le_add (filterL_time_le _ (c := 2 * d + 1) ?_ _) (key _ _ ?_ ?_)) ?_
  · intro j
    simp only [ltN_time]
    have := sizeN_le j.val; have := sizeN_le ℓ.2.val; have := j.isLt; have := ℓ.2.isLt
    omega
  · intro j
    simp only [time_bind, slotM_time]
    split <;> simp
  · rw [filterL_val]
    exact (List.length_filter_le _ _).trans (List.length_finRange).le
  · simp only [List.length_finRange]
    nlinarith

theorem trkStepM_time_le {K : ℕ} (req : List (V × Option (MoveType V d))) (c : V)
    (mt : MoveType V d) (t : Fin (K + 2)) :
    (trkStepM req c mt t).time ≤ req.length * (gT V d + 1) + 2 * gT V d + 4 * K + 10 := by
  unfold trkStepM
  simp only [time_bind]
  have h1 := findL_time_le (fun x : V × Option (MoveType V d) => eqC (gT V d) x.1 c)
    (c := gT V d) (fun _ => le_rfl) req
  have hc := capIncM_time_le t true
  split
  · simp only [time_pure]; omega
  · simp only [time_pure]; omega
  · simp only [time_bind, eqC_time, ceW]
    split
    · simp only [time_bind, time_pure]; omega
    · simp only [time_pure]; omega

/-- The declared cost of one automaton move (a uniform bound, `cStepM_time_le`). -/
def cStepT (V : Type) [Fintype V] (d : ℕ) (cs : CSpec V d) (K : ℕ) : ℕ :=
  2 * gT V d + (d * (2 * d + gT V d + 3) + 2) +
    (cs.req.length * (gT V d + 1) + 2 * gT V d + 4 * K + 10) + ((d + 1) * (gT V d + 1) + 1) +
    (cs.Da.length * (ceT V d + 1) + 1) + (cs.Db.length * (ceT V d + 1) + 1) +
    2 * (4 * cs.J + 8)

theorem cStepM_time_le (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Letter d) : (cStepM P cs K u ℓ).time ≤ cStepT V d cs K := by
  obtain ⟨w, a, b, t⟩ := u
  unfold cStepT
  cases w with
  | dead => simp [cStepM]
  | dart p c =>
    simp only [cStepM, time_bind, slotM_time, slotM_val]
    rcases P.slots c p (ℓ.1 ℓ.2) with _ | x
    · simp only [time_pure]; omega
    · simp only [time_bind, memSM_time, memSM_val]
      by_cases hx : x ∈ P.S
      · simp only [hx, decide_true, if_true, time_bind, time_pure]
        have he := earlierLM_time_le P p c ℓ
        have ht := trkStepM_time_le (K := K) cs.req c (p, ℓ) t
        have hel : ((earlierLM P p c ℓ).val).length ≤ d := by
          rw [NV.earlierLM_val]; exact length_earlierL_le P p c ℓ
        have hav : ∀ y : V, (anyL (eqC (gT V d) y) (c :: (earlierLM P p c ℓ).val)).time ≤
            (d + 1) * (gT V d + 1) + 1 := fun y => by
          have := anyL_time_le (eqC (gT V d) y) (c := gT V d) (fun _ => le_rfl)
            (c :: (earlierLM P p c ℓ).val)
          have h' : (c :: (earlierLM P p c ℓ).val).length * (gT V d + 1) ≤
              (d + 1) * (gT V d + 1) := Nat.mul_le_mul_right _ (by simp; omega)
          omega
        have hia := anyL_time_le (eqC (ceT V d) (c, (p, ℓ))) (c := ceT V d) (fun _ => le_rfl)
          cs.Da
        have hib := anyL_time_le (eqC (ceT V d) (c, (p, ℓ))) (c := ceT V d) (fun _ => le_rfl)
          cs.Db
        have hca := capIncM_time_le a (anyL (eqC (ceT V d) (c, (p, ℓ))) cs.Da).val
        have hcb := capIncM_time_le b (anyL (eqC (ceT V d) (c, (p, ℓ))) cs.Db).val
        rcases cs.xa with _ | y
        · simp only [time_pure, time_bind]
          have := Nat.zero_le ((d + 1) * (gT V d + 1))
          linarith
        · simp only [time_bind, time_pure]
          have := hav y
          linarith
      · simp only [hx, decide_false, Bool.false_eq_true, if_false, time_pure]; omega

theorem cNextM_time_le (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Fin (CITN.nL d)) : (cNextM P cs K u ℓ).time ≤ CITN.nL d + cStepT V d cs K := by
  simp only [cNextM, time_bind, readF, time_charge, val_charge, time_pure]
  have := cStepM_time_le P cs K u (letQ ℓ); have := ℓ.isLt; omega

theorem cArrM_time_le (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Fin (CITN.nL d)) : (cArrM P cs K u ℓ).time ≤ CITN.nL d + cStepT V d cs K := by
  simp only [cArrM, time_bind, readF, time_charge, val_charge, time_pure]
  have := cStepM_time_le P cs K u (letQ ℓ); have := ℓ.isLt; omega

theorem cErsM_time_le (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Fin (CITN.nL d)) : (cErsM P cs K u ℓ).time ≤ CITN.nL d + cStepT V d cs K := by
  simp only [cErsM, time_bind, readF, time_charge, val_charge, time_pure]
  have := cStepM_time_le P cs K u (letQ ℓ); have := ℓ.isLt; omega

theorem cWtM_time_le (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Fin (CITN.nL d)) : (cWtM P cs K u ℓ).time ≤ CITN.nL d + cStepT V d cs K := by
  simp only [cWtM, time_bind, readF, time_charge, val_charge, time_pure]
  have := cStepM_time_le P cs K u (letQ ℓ); have := ℓ.isLt; omega

/-- Honest callbacks at the explicit price `nL d + cStepT + cF` (`cF` bounds the final weight). -/
theorem cHonestT (P : DirectedProblem V d) (cs : CSpec V d) (K s : ℕ) (fin : CSt V cs.J K → ℚ)
    (finM : CSt V cs.J K → TimeM ℚ) (cF : ℕ)
    (hfin : ∀ u, (finM u).val = fin u ∧ (finM u).time ≤ cF) :
    InstM.Honest (I := cInst P cs K s fin)
      ⟨cNextM P cs K, cArrM P cs K, cErsM P cs K, fun _ => cWtM P cs K, finM, ceS V d cs.J K,
        gT V d⟩ (CITN.nL d + cStepT V d cs K + cF) where
  next_val u ℓ := NV.cNextM_val P cs K u ℓ
  arr_val u ℓ := NV.cArrM_val P cs K u ℓ
  ers_val u ℓ := NV.cErsM_val P cs K u ℓ
  wt_val _ u ℓ := NV.cWtM_val P cs K u ℓ
  fin_val u := (hfin u).1
  next_time u ℓ := (cNextM_time_le P cs K u ℓ).trans (Nat.le_add_right _ _)
  arr_time u ℓ := (cArrM_time_le P cs K u ℓ).trans (Nat.le_add_right _ _)
  ers_time u ℓ := (cErsM_time_le P cs K u ℓ).trans (Nat.le_add_right _ _)
  wt_time _ u ℓ := (cWtM_time_le P cs K u ℓ).trans (Nat.le_add_right _ _)
  fin_time u := (hfin u).2.trans (Nat.le_add_left _ _)

/-- **Engine A on a counter instance: time** (`EngA.engAM_time_le` at the honest price of
`cHonestT`). -/
theorem engCM_time_le : ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (d : ℕ)
    (P : DirectedProblem V d) (cs : CSpec V d) (K s : ℕ) (fin : CSt V cs.J K → ℚ)
    (finM : CSt V cs.J K → TimeM ℚ) (cF M D nE : ℕ) (start : List (Rec (CSt V cs.J K) V)),
    (∀ u, (finM u).val = fin u ∧ (finM u).time ≤ cF) →
    (cInst P cs K s fin).Valid D start → ErsLE (cInst P cs K s fin) start nE →
      (engCM P cs K s fin finM M start).time ≤
        (s + CITN.nL d + M + Fintype.card (CSt V cs.J K) + nE + start.length + Nat.size D +
          (CITN.nL d + cStepT V d cs K + cF) + ceS V d cs.J K + gT V d + 2) ^ C := by
  obtain ⟨C, hC⟩ := engAM_time_le
  refine ⟨C, fun V _ _ d P cs K s fin finM cF M D nE start hfin hv he => ?_⟩
  have H := hC (CSt V cs.J K) V (cInst P cs K s fin)
    ⟨cNextM P cs K, cArrM P cs K, cErsM P cs K, fun _ => cWtM P cs K, finM, ceS V d cs.J K,
      gT V d⟩ start M D nE (CITN.nL d + cStepT V d cs K + cF) hv he
    (cHonestT P cs K s fin finM cF hfin)
  exact H

/-- **CN-M2 from two parts** (`citNM = mkParM >>= citNPM`, `CITNMDefs.lean:646`): a time bound
for `mkParM` and one for `citNPM` **at the record `mkPar`** give the frozen shape of
`CITNMNodes.lean:42`. -/
theorem citNM_time_le_of_parts
    (H_mkParM : ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc n h : ℕ) (η : ℚ), 0 < η →
      (mkParM ⟨kθ, kp, kc⟩ n h η).time ≤ (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ C)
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
          (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C
        := by
  intro kθ kp
  obtain ⟨C1, h1⟩ := H_mkParM kθ kp
  obtain ⟨C2, h2⟩ := H_citNPM kθ kp
  refine ⟨C1 + C2 + 1, ?_⟩
  intro kc ceK cL N V _ _ P 𝔗 sE lawM h η K Ns mm B hη hL hN hT
  set S := Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2
    with hS
  have hS2 : 2 ≤ S := by omega
  have hA := h1 kc (Fintype.card V) h η hη
  have hB := h2 kc ceK cL N V P 𝔗 sE lawM h η K Ns mm B hη hL hN hT
  have hbase : Fintype.card V + h + sizeQ η + ⌈η⁻¹⌉₊ + 2 ≤ S := by
    have := Nat.one_le_pow 𝔗.k (N + 1) (Nat.succ_pos N)
    omega
  unfold citNM
  rw [time_bind, mkParM_val]
  have e1 : (Fintype.card V + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ C1 ≤ S ^ (C1 + C2) :=
    (Nat.pow_le_pow_left hbase C1).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have e2 : S ^ C2 ≤ S ^ (C1 + C2) := Nat.pow_le_pow_right (by omega) (by omega)
  have e3 : S ^ (C1 + C2 + 1) = S ^ (C1 + C2) * S := pow_succ S (C1 + C2)
  have e4 : 2 * S ^ (C1 + C2) ≤ S ^ (C1 + C2) * S := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hS2
  calc (mkParM ⟨kθ, kp, kc⟩ (Fintype.card V) h η).time +
        (citNPM (Fintype.card V) ceK P 𝔗 sE lawM (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).time
      ≤ S ^ (C1 + C2) + (ceK + 1) * S ^ (C1 + C2) :=
        Nat.add_le_add (hA.trans e1) (hB.trans (Nat.mul_le_mul_left _ e2))
    _ ≤ (ceK + 1) * (2 * S ^ (C1 + C2)) := by nlinarith
    _ ≤ (ceK + 1) * S ^ (C1 + C2 + 1) := by rw [e3]; exact Nat.mul_le_mul_left _ e4

end CritFPTAS.CITNM.NT
