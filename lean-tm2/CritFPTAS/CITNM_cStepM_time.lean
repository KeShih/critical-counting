import CritFPTAS.CITNMN_val

/-!
# CN-M2 helper: a state- and letter-independent price for the counter automaton `cStepM`

`(cStepM P cs K u ℓ).time ≤ cStepB V d cs K` for every state `u` and letter `ℓ`, with `cStepB`
polynomial in `gT V d`, `d`, the list lengths of `cs` and the caps `J, K`; hence the callbacks of
`engCM` (`cNextM`, `cArrM`, `cErsM`, `cWtM`, `CITNMDefs.lean:96`–`120`) cost at most
`nL d + cStepB`. This is the time half of `EngA.InstM.Honest` that `EngA.engAM_time_le` needs at a
*polynomial* price (`NV.cHonest`, `CITNMN_val.lean:137`, gives only an existential price).

Reuse: `slotM_time`, `memSM_time` (`EngAKernel.lean:57,61`), `filterL_time`, `flatMapL_time_le`,
`findL_time_le`, `anyL_time_le`, `eqC_time`, `readF_time_le`, `size_le_self` (old project),
`NV.earlierLM_val`. Searches (grep `CritFPTAS`, `CriticalCounting`): no `cStepM_time`,
`earlierLM_time`, `trkStepM_time`, `capIncM_time` exists.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.CS

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS CritFPTAS.EngA CritFPTAS.KEnum CritFPTAS.CITN CritFPTAS.CITNM

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Price of `capIncM` at cap `J`. -/
theorem capIncM_time_le {J : ℕ} (a : Fin (J + 2)) (b : Bool) :
    (capIncM a b).time ≤ 3 * J + 8 := by
  cases b
  · simp [capIncM]
  · simp only [capIncM, Costfix.checkedM_eq, if_true, time_bind, addN, leN, time_charge, time_pure, val_charge]
    have h1 := size_le_self a.val
    have h2 := size_le_self 1
    have h3 := size_le_self (a.val + 1)
    have h4 := size_le_self (J + 1)
    have ha := a.isLt
    simp only [sizeN]
    by_cases hc : a.val + 1 ≤ J + 1
    · erw [dif_pos hc, time_pure]
      omega
    · erw [dif_neg hc, time_pure]
      omega

/-- Price of `earlierLM`. -/
theorem earlierLM_time_le (P : DirectedProblem V d) (p : Option V) (c : V) (ℓ : Letter d) :
    (earlierLM P p c ℓ).time ≤ d * (2 * d + 2) + 1 + (d * (gT V d + 1) + 1) := by
  simp only [earlierLM, time_bind]
  have hf : (filterL (fun j : Fin d => ltN j.val ℓ.2.val) (List.finRange d)).time ≤
      d * (2 * d + 2) + 1 := by
    rw [filterL_time]
    have : ((List.finRange d).map fun j : Fin d => (ltN j.val ℓ.2.val).time).sum ≤
        (List.finRange d).length * (2 * d + 1) := by
      refine hc_sum_map_le_mul _ _ fun j _ => ?_
      simp only [ltN_time, sizeN]
      have := size_le_self j.val
      have := size_le_self ℓ.2.val
      have := j.isLt
      have := ℓ.2.isLt
      omega
    rw [List.length_finRange] at this
    simp only [List.length_finRange]
    rw [Nat.mul_succ] at *
    nlinarith
  have hlen : (filterL (fun j : Fin d => ltN j.val ℓ.2.val) (List.finRange d)).val.length ≤ d := by
    rw [filterL_val]
    exact (List.length_filter_le _ _).trans (by simp)
  refine Nat.add_le_add hf ((flatMapL_time_le _ (c := gT V d) (fun j => ?_) _).trans ?_)
  · simp only [time_bind, slotM_time]
    split <;> simp
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1

/-- Length of `earlierLM`'s value. -/
theorem earlierLM_length_le (P : DirectedProblem V d) (p : Option V) (c : V) (ℓ : Letter d) :
    (earlierLM P p c ℓ).val.length ≤ d := by
  rw [NV.earlierLM_val]
  unfold earlierL
  exact (List.length_filterMap_le _ _).trans ((List.length_filter_le _ _).trans (by simp))

/-- Price of `trkStepM`. -/
theorem trkStepM_time_le {K : ℕ} (req : List (V × Option (MoveType V d))) (c : V)
    (mt : MoveType V d) (t : Fin (K + 2)) :
    (trkStepM req c mt t).time ≤ req.length * (gT V d + 1) + 1 + (ceW V d + (3 * K + 8)) := by
  simp only [trkStepM, time_bind]
  have hf := findL_time_le (fun x : V × Option (MoveType V d) => eqC (gT V d) x.1 c)
    (c := gT V d) (fun _ => le_of_eq (eqC_time _ _ _)) req
  generalize (findL (fun x => eqC (gT V d) x.1 c) req).val = o
  rcases o with _ | ⟨_, _ | τ⟩
  · simp only [time_pure]; omega
  · simp only [time_pure]; omega
  · simp only [time_bind, eqC_time]
    have hc := capIncM_time_le t true
    split
    · simp only [time_bind, time_pure]; omega
    · simp only [time_pure]; omega

/-- **The price of one automaton step** (state- and letter-independent). -/
def cStepB (V : Type) [Fintype V] (d : ℕ) (cs : CSpec V d) (K : ℕ) : ℕ :=
  2 * gT V d + (d * (2 * d + 2) + 1 + (d * (gT V d + 1) + 1)) +
    (cs.req.length * (gT V d + 1) + 1 + (ceW V d + (3 * K + 8))) +
    ((d + 1) * (gT V d + 1) + 1) +
    (cs.Da.length * (ceT V d + 1) + 1) + (cs.Db.length * (ceT V d + 1) + 1) +
    2 * (3 * cs.J + 8)

/-- **`cStepM_time_le`**: every step of the counter automaton costs at most `cStepB`. -/
theorem cStepM_time_le (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Letter d) : (cStepM P cs K u ℓ).time ≤ cStepB V d cs K := by
  obtain ⟨w, a, b, t⟩ := u
  unfold cStepB
  cases w with
  | dead => simp [cStepM]
  | dart p c =>
    simp only [cStepM, time_bind, slotM_time]
    generalize (slotM P c p (ℓ.1 ℓ.2)).val = o
    rcases o with _ | x
    · simp only [time_pure]; omega
    · simp only [time_bind, memSM_time]
      generalize (memSM P x).val = bS
      cases bS
      · simp only [Bool.false_eq_true, if_false, time_pure]; omega
      · simp only [if_true, time_bind]
        have he := earlierLM_time_le P p c ℓ
        have hl := earlierLM_length_le P p c ℓ
        have ht := trkStepM_time_le (K := K) cs.req c (p, ℓ) t
        generalize (earlierLM P p c ℓ).val = el at hl
        generalize (trkStepM (K := K) cs.req c (p, ℓ) t).val = tr
        have hia := anyL_time_le (eqC (ceT V d) (c, (p, ℓ))) (c := ceT V d)
          (fun _ => le_of_eq (eqC_time _ _ _)) cs.Da
        have hib := anyL_time_le (eqC (ceT V d) (c, (p, ℓ))) (c := ceT V d)
          (fun _ => le_of_eq (eqC_time _ _ _)) cs.Db
        have hca := capIncM_time_le a (anyL (eqC (ceT V d) (c, (p, ℓ))) cs.Da).val
        have hcb := capIncM_time_le b (anyL (eqC (ceT V d) (c, (p, ℓ))) cs.Db).val
        have hdl : (el.length + 1) * (gT V d + 1) ≤ (d + 1) * (gT V d + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hany := fun y => anyL_time_le (eqC (gT V d) y) (c := gT V d)
          (fun _ => le_of_eq (eqC_time _ _ _)) (c :: el)
        simp only [List.length_cons] at hany
        rcases hxa : cs.xa with _ | y
        · simp only [time_bind, time_pure]; omega
        · simp only [time_bind, time_pure]
          have := hany y
          omega

/-- Price of the `engCM` callbacks (`cNextM`, `cArrM`, `cErsM`, `cWtM`). -/
theorem cCall_time_le (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K)
    (ℓ : Fin (CITN.nL d)) :
    (cNextM P cs K u ℓ).time ≤ CITN.nL d + cStepB V d cs K ∧
    (cArrM P cs K u ℓ).time ≤ CITN.nL d + cStepB V d cs K ∧
    (cErsM P cs K u ℓ).time ≤ CITN.nL d + cStepB V d cs K ∧
    (cWtM P cs K u ℓ).time ≤ CITN.nL d + cStepB V d cs K := by
  have hr := readF_time_le (letQ (d := d)) ℓ
  have hs := cStepM_time_le P cs K u ((readF (letQ (d := d)) ℓ).val)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [cNextM, cArrM, cErsM, cWtM, time_bind, time_pure]
    omega

/-- **Honest callbacks of a counter instance at a polynomial price** `nL d + cStepB + cF`, `cF` a
price of the final weight. -/
theorem cHonest_poly (P : DirectedProblem V d) (cs : CSpec V d) (K s : ℕ)
    (fin : CSt V cs.J K → ℚ) (finM : CSt V cs.J K → TimeM ℚ) (cF : ℕ)
    (hfin : ∀ u, (finM u).val = fin u ∧ (finM u).time ≤ cF) :
    InstM.Honest (I := cInst P cs K s fin)
      ⟨cNextM P cs K, cArrM P cs K, cErsM P cs K, fun _ => cWtM P cs K, finM, ceS V d cs.J K,
        gT V d⟩ (CITN.nL d + cStepB V d cs K + cF) where
  next_val u ℓ := NV.cNextM_val P cs K u ℓ
  arr_val u ℓ := NV.cArrM_val P cs K u ℓ
  ers_val u ℓ := NV.cErsM_val P cs K u ℓ
  wt_val _ u ℓ := NV.cWtM_val P cs K u ℓ
  fin_val u := (hfin u).1
  next_time u ℓ := (cCall_time_le P cs K u ℓ).1.trans (Nat.le_add_right _ _)
  arr_time u ℓ := (cCall_time_le P cs K u ℓ).2.1.trans (Nat.le_add_right _ _)
  ers_time u ℓ := (cCall_time_le P cs K u ℓ).2.2.1.trans (Nat.le_add_right _ _)
  wt_time _ u ℓ := (cCall_time_le P cs K u ℓ).2.2.2.trans (Nat.le_add_right _ _)
  fin_time u := (hfin u).2.trans (Nat.le_add_left _ _)

end CritFPTAS.CITNM.CS
