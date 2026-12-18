import CriticalCounting.Walks.Cost.HCTrial

/-!
# Walks/Cost/HCTrialTime: the time of one trial in terms of the time of one level step

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3
(see `HCTrial.lean`): "Compute the top ratio within `θ`, project it onto `[1, 1+λ]` and multiply
the ratios exactly."

## Main results (under `LevelSpec P lvM pp TL Dg Bg Np`, `2 ≤ d`, `sizeQ θ ≤ Sθ`)

`LevelSpec` bounds the time of a level only for input predictors satisfying the invariant
`PredInv Dg Bg Np` (see `HCTrial.lean`); `queryGo_inv` propagates the invariant from the start
predictor `[]` through the levels `t < pp.H`, so every level executed by a trial is covered.
The invariant gives each predictor its own common denominator `0 < D ≤ Dg`; the root prediction
lies on the grid of that `D` (`predVal_root_grid`), and every size bound below goes through
`gsz D _ ≤ gsz Dg _` (`gsz_mono`).  (`0 < Dg` is the field `LevelSpec.den_pos`.)

* `portAngleM_time_le`: one port angle costs at most `tPort` (a directed root, `H` level steps,
  the root prediction, the projection); its value (when defined) has size `≤ SyA = gsz Dg
  (2 Np Bg) + 3`;
* `stepRatioM_time_le`: one deletion step costs at most `tStepR`;
* `sizeQ_trialProd_le`: the product of `N` top ratios has size `≤ N SR + 2`,
  `SR = 2 SL d + 4 Sθ + 37` (exact multiplication of dyadic-rounded ratios);
* **`trialProdM_time_le`**: `(trialProdM P lvM pp l S).time ≤ N · tDel` for `l.length ≤ N`, with
  `tDel = tStepR + g + (SR + N SR + 3)²`.
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith
open CriticalCounting.Walks.HardCore.Alg (Par Pred)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- The size cap of a root prediction. -/
def Sy0 (Dg Bg Np : ℕ) : ℕ := gsz Dg (Np * (2 * Bg))

omit [Fintype V] [DecidableRel G.Adj] in
/-- The root prediction lies on the grid of the predictor's own common denominator `D`. -/
theorem predVal_root_grid (st : HState V d) (h : ℕ) (pr : Pred d 0) {D Bg Np : ℕ}
    (hlen : pr.length ≤ Np) (hg : ∀ q ∈ pr, OnGrid D Bg q.2) :
    OnGrid D (Np * (2 * Bg)) (Alg.predVal P st h pr word0) := by
  unfold Alg.predVal
  have := OnGrid.list_sum (l := pr.map fun q => q.2 * (Bker h (Sample.agreeC P st word0 q.1) : ℚ))
    (D := D) (B := 2 * Bg) (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have h2 := agreeC_le P st word0 q.1
      have hB : Bker h (Sample.agreeC P st word0 q.1) ≤ 2 := by
        have := Bker_le_two_pow h (Sample.agreeC P st word0 q.1)
        have : 2 ^ Sample.agreeC P st word0 q.1 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h2
        omega
      have := (hg q hq).mul (OnGrid.natCast (D := 1) hB)
      rw [mul_one, mul_comm Bg] at this
      exact this)
  rw [List.length_map] at this
  exact this.mono (Nat.mul_le_mul_right _ hlen)

omit [Fintype V] [DecidableRel G.Adj] in
theorem queryGo_out {lvM : LevelM V d} {pp : Par} {TL Dg Bg Np : ℕ}
    (hS : LevelSpec P lvM pp TL Dg Bg Np) (st : HState V d) {pr : Pred d 0}
    (hqo : Alg.queryGo P st pp pp.H 0 = some pr) : PredInv Dg Bg Np pr :=
  queryGo_inv P hS st pp.H 0 (by omega) pr hqo

omit [Fintype V] [DecidableRel G.Adj] in
theorem queryRoot_size {lvM : LevelM V d} {pp : Par} {TL Dg Bg Np : ℕ}
    (hS : LevelSpec P lvM pp TL Dg Bg Np) (st : HState V d) {y : ℚ}
    (hy : Alg.queryRoot P st pp = some y) : sizeQ y ≤ Sy0 Dg Bg Np := by
  unfold Alg.queryRoot at hy
  rcases hqo : Alg.queryGo P st pp pp.H 0 with _ | pr
  · rw [hqo] at hy; simp at hy
  · rw [hqo, Option.map_some, Option.some.injEq] at hy
    subst hy
    obtain ⟨hlen, D, hD, hDD, hg⟩ := queryGo_out P hS st hqo
    exact ((predVal_root_grid P st pp.h pr hlen hg).sizeQ_le hD).trans (gsz_mono hDD le_rfl)

omit [DecidableRel G.Adj] in
theorem queryRootM_time_le {lvM : LevelM V d} {pp : Par} {TL Dg Bg Np : ℕ}
    (hS : LevelSpec P lvM pp TL Dg Bg Np) (st : HState V d) :
    (queryRootM P lvM st pp).time ≤ pp.H * TL + Np * (tRootTerm V d pp.h (Sy0 Dg Bg Np) +
      (2 * Sy0 Dg Bg Np + 1) ^ 2) := by
  simp only [queryRootM, time_bind', queryGoM_val P lvM st pp (hS.val st)]
  have hq := queryGoM_time_le P hS st pp.H 0 (by omega)
  rcases hqo : Alg.queryGo P st pp pp.H 0 with _ | pr
  · simp only [time_pure]; omega
  · dsimp only
    simp only [time_bind', time_pure, add_zero]
    have := predValM_root_time_le P st pp.h pr (queryGo_out P hS st hqo)
    unfold Sy0
    omega

theorem projAngleM_time_le (y : ℚ) {S : ℕ} (hy : sizeQ y ≤ S) :
    (projAngleM y).time ≤ 2 * (S + 5) ^ 2 := by
  simp only [projAngleM, time_bind', leQ_v, time_pure, add_zero]
  have e1 : (hc_leQ 2 y).time ≤ (S + 5) ^ 2 := by
    show (sizeQ 2 + sizeQ y + 1) ^ 2 ≤ _
    rw [sizeQ_two]; exact Nat.pow_le_pow_left (by omega) 2
  have e2 : ∀ c : Bool, (hc_leQ 0 (if c = true then 2 else y)).time ≤ (S + 5) ^ 2 := by
    intro c
    show (sizeQ 0 + sizeQ (if c = true then 2 else y) + 1) ^ 2 ≤ _
    rw [sizeQ_zero]
    refine Nat.pow_le_pow_left ?_ 2
    split
    · rw [sizeQ_two]; omega
    · omega
  have := e2 (decide (2 ≤ y))
  omega

/-- The time bound of one port angle. -/
def tPort (V : Type) [Fintype V] (d H h TL Dg Bg Np : ℕ) : ℕ :=
  (2 * d + 6) * gU V d + (H * TL + Np * (tRootTerm V d h (Sy0 Dg Bg Np) +
    (2 * Sy0 Dg Bg Np + 1) ^ 2) + 2 * (Sy0 Dg Bg Np + 5) ^ 2)

omit [DecidableRel G.Adj] in
theorem portAngleM_time_le {lvM : LevelM V d} {pp : Par} {TL Dg Bg Np : ℕ}
    (hS : LevelSpec P lvM pp TL Dg Bg Np) (S : Finset V) (v : V) (i : Fin (d + 1)) :
    (portAngleM P lvM pp S v i).time ≤ tPort V d pp.H pp.h TL Dg Bg Np := by
  simp only [portAngleM, time_bind', val_charge, time_charge]
  unfold tPort
  rcases Alg.rootChildC P S v i with _ | st
  · simp only [time_pure]; omega
  · dsimp only
    simp only [time_bind', queryRootM_val P lvM st pp (hS.val st)]
    have h1 := queryRootM_time_le P hS st
    rcases hr : Alg.queryRoot P st pp with _ | y
    · simp only [time_pure]; omega
    · dsimp only
      simp only [time_bind', time_pure, add_zero]
      have := projAngleM_time_le y (queryRoot_size P hS st hr)
      omega

/-- The size cap of the angles of a deletion step. -/
def SyA (Dg Bg Np : ℕ) : ℕ := Sy0 Dg Bg Np + 3

omit [Fintype V] [DecidableRel G.Adj] in
theorem portAngle_size {lvM : LevelM V d} {pp : Par} {TL Dg Bg Np : ℕ}
    (hS : LevelSpec P lvM pp TL Dg Bg Np) (S : Finset V) (v : V) (i : Fin (d + 1))
    {y : ℚ} (hy : Alg.portAngle P pp S v i = some y) : sizeQ y ≤ SyA Dg Bg Np := by
  unfold Alg.portAngle at hy
  unfold SyA
  rcases hc : Alg.rootChildC P S v i with _ | st
  · rw [hc] at hy
    simp only [Option.some.injEq] at hy; subst hy; rw [sizeQ_zero]; omega
  · rw [hc] at hy
    try simp only at hy
    rcases hr : Alg.queryRoot P st pp with _ | y'
    · rw [hr] at hy; simp at hy
    · rw [hr, Option.map_some, Option.some.injEq] at hy
      subst hy
      have hg := queryRoot_size P hS st hr
      unfold projAngle clampQ
      rcases le_total 0 (min 2 y') with h0 | h0
      · rw [max_eq_right h0]
        rcases min_choice 2 y' with h1 | h1 <;> rw [h1]
        · rw [sizeQ_two]; omega
        · omega
      · rw [max_eq_left h0, sizeQ_zero]; omega

/-- The time bound of one deletion step (`d + 1` port angles and the top ratio). -/
def tStepR (V : Type) [Fintype V] (d H h TL Dg Bg Np Sθ : ℕ) : ℕ :=
  ((d + 1) * (tPort V d H h TL Dg Bg Np + 1) + 1) + ((d + 1) * (d + 1 + 1) + 1) +
    (tLam d + tTop (d + 1) (d + 1) (SyA Dg Bg Np) Sθ (SL d))

omit [DecidableRel G.Adj] in
theorem stepRatioM_time_le (hd : 2 ≤ d) {lvM : LevelM V d} {pp : Par} {TL Dg Bg Np Sθ : ℕ}
    (hS : LevelSpec P lvM pp TL Dg Bg Np) (hθ : sizeQ pp.θ ≤ Sθ)
    (S : Finset V) (v : V) :
    (stepRatioM P lvM pp S v).time ≤ tStepR V d pp.H pp.h TL Dg Bg Np Sθ := by
  simp only [stepRatioM, time_bind', optVecM, val_bind', tabF_val, allL_val, val_charge, pure_v]
  have h1 := tabF_time_le (portAngleM P lvM pp S v) (c := tPort V d pp.H pp.h TL Dg Bg Np)
    (fun i => portAngleM_time_le P hS S v i)
  have h2 := allL_time_le (fun i : Fin (d + 1) =>
    charge ((portAngleM P lvM pp S v i).val.isSome) (i.val + 1)) (c := d + 1)
    (fun i => by show i.val + 1 ≤ d + 1; have := i.isLt; omega) (List.finRange (d + 1))
  rw [List.length_finRange] at h2
  simp only [time_pure, add_zero] at *
  unfold tStepR
  split
  · simp only [time_pure]; omega
  · rename_i y hy
    simp only [time_bind', time_pure, add_zero]
    have hy' : ∀ i, sizeQ (y i) ≤ SyA Dg Bg Np := by
      intro i
      have hall := hy
      split_ifs at hall with hb
      cases hall
      have hsome : ((portAngleM P lvM pp S v i).val).isSome := by
        rw [List.all_eq_true] at hb
        simpa using hb i (List.mem_finRange i)
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
      show sizeQ (((portAngleM P lvM pp S v i).val).getD 0) ≤ _
      rw [ha, Option.getD_some]
      rw [portAngleM_val P lvM pp hS.val] at ha
      exact portAngle_size P hS S v i ha
    have := topRatioM_time_le hd pp.θ y hy' hθ
    omega

/-- The size cap of one top ratio. -/
def SR (d Sθ : ℕ) : ℕ := 2 * SL d + 4 * Sθ + 37

omit [Fintype V] [DecidableRel G.Adj] in
theorem sizeQ_trialProd_le (hd : 2 ≤ d) (pp : Par) {Sθ : ℕ} (hθ : sizeQ pp.θ ≤ Sθ) :
    ∀ (l : List V) (S : Finset V) {z : ℚ}, Alg.trialProd P pp l S = some z →
      sizeQ z ≤ l.length * SR d Sθ + 2
  | [], S, z, h => by
    simp only [Alg.trialProd, Option.some.injEq] at h
    subst h; simp
  | v :: l, S, z, h => by
    simp only [Alg.trialProd] at h
    rcases hr : Alg.stepRatio P pp S v with _ | r
    · rw [hr] at h; simp at h
    · rw [hr, Option.bind_some] at h
      rcases hz : Alg.trialProd P pp l (S.erase v) with _ | z'
      · rw [hz] at h; simp at h
      · rw [hz, Option.map_some, Option.some.injEq] at h
        subst h
        have ih := sizeQ_trialProd_le hd pp hθ l (S.erase v) hz
        have hrs : sizeQ r ≤ SR d Sθ := by
          unfold Alg.stepRatio at hr
          rcases hy : Alg.optVec (Alg.portAngle P pp S v) with _ | y
          · rw [hy] at hr; simp at hr
          · rw [hy, Option.map_some, Option.some.injEq] at hr
            subst hr
            have := sizeQ_topRatio_le hd pp.θ y
            unfold SR; omega
        have := sizeQ_mul_le r z'
        rw [List.length_cons, Nat.succ_mul]
        omega

/-- The time bound of one deletion step of the product. -/
def tDel (V : Type) [Fintype V] (d H h TL Dg Bg Np Sθ N : ℕ) : ℕ :=
  tStepR V d H h TL Dg Bg Np Sθ + gU V d + (SR d Sθ + N * SR d Sθ + 3) ^ 2

omit [DecidableRel G.Adj] in
/-- **The time of one trial** (given the level-step interface). -/
theorem trialProdM_time_le (hd : 2 ≤ d) {lvM : LevelM V d} {pp : Par} {TL Dg Bg Np Sθ N : ℕ}
    (hS : LevelSpec P lvM pp TL Dg Bg Np) (hθ : sizeQ pp.θ ≤ Sθ) :
    ∀ (l : List V) (S : Finset V), l.length ≤ N →
      (trialProdM P lvM pp l S).time ≤ l.length * tDel V d pp.H pp.h TL Dg Bg Np Sθ N
  | [], _, _ => by simp [trialProdM]
  | v :: l, S, hN => by
    simp only [trialProdM, time_bind', stepRatioM_val P lvM pp hS.val]
    have h1 := stepRatioM_time_le P hd hS hθ S v
    rw [List.length_cons, Nat.succ_mul]
    unfold tDel
    rcases hr : Alg.stepRatio P pp S v with _ | r
    · dsimp only; simp only [time_pure]; omega
    · dsimp only
      simp only [time_bind', time_charge, val_charge, trialProdM_val P lvM pp hS.val]
      have hlN : l.length ≤ N := by simp only [List.length_cons] at hN; omega
      have ih := trialProdM_time_le hd hS hθ (N := N) l (S.erase v) hlN
      unfold tDel at ih
      rcases hz : Alg.trialProd P pp l (S.erase v) with _ | z
      · dsimp only; simp only [time_pure]; omega
      · dsimp only
        simp only [time_bind', mulQ, time_charge, time_pure, add_zero]
        have hzs := sizeQ_trialProd_le P hd pp hθ l (S.erase v) hz
        have hrs : sizeQ r ≤ SR d Sθ := by
          unfold Alg.stepRatio at hr
          rcases hy : Alg.optVec (Alg.portAngle P pp S v) with _ | y
          · rw [hy] at hr; simp at hr
          · rw [hy, Option.map_some, Option.some.injEq] at hr
            subst hr
            have := sizeQ_topRatio_le hd pp.θ y
            unfold SR; omega
        have h3 : (sizeQ r + sizeQ z + 1) ^ 2 ≤ (SR d Sθ + N * SR d Sθ + 3) ^ 2 := by
          have := Nat.mul_le_mul_right (SR d Sθ) hlN
          exact Nat.pow_le_pow_left (by omega) 2
        omega

end CriticalCounting.Walks.Cost
