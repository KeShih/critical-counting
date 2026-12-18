import CriticalCounting.Walks.Cost.HCBrute

/-!
# Walks/Cost/HCAlgM: one trial, the driver and the raw-graph algorithm in the cost model

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §1, §3.3:

> We use an accuracy of the form `2^{-k}`, rounding down within a factor two if necessary. …
> Put `θ = ε/(16Δ(n+2)²)`. Try `l = 1, 2, 4, …`, and for each `l` try `1 ≤ h ≤ l`.

* `accQM` (`= Alg.accQ`), `accQ_accQ` (rounding is idempotent: `accQ (accQ ε) = accQ ε`), hence
  `hcAlgP_accQ`: the driver gives the same output on `ε` and on `accQ ε`, and
  `acceptOrder_accQ`, `ordCap_accQ`;
* **`trialM`** (one trial: `accQM`, `mkParM`, HC-cost-pre's `trialProdM` with the level mirror
  `lvlStepM`), `trialM_val` (`= Alg.trialAt`), **`trialM_time_le`** (`≤ tTrial …`, from
  `lvlSpec` and HC-cost-pre's `trialProdM_time_le`);
* `degOKM` (`= decide (DegOK G d)`, `n²` adjacency queries);
* **`hcAlgM`**: the raw-graph algorithm `Alg.hcAlg` on `Fin n` (degree guard, port numbering of
  the increasing neighbour order, deletion order `0, …, n−1`, the accuracy rounded once, the
  driver `hcAlgPM` of HC-cost-pre with `trialM` and the fallback `bruteHCM`);
  **`hcAlgM_val`**: `(hcAlgM G Δ ε).val = Alg.hcAlg G Δ ε` (unconditional);
* **`hcAlgM_time_le_of_accept`**: for `Δ ≥ 3`, degrees `≤ Δ`, and the acceptance hypothesis
  with order bound `Lst` (the form of HC-cost-pre's `hcAlgPM_time_le_of_accept`), an explicit
  bound `tAll …`: input rounding + driver with every executed trial charged
  `TbSum = ∑_{l ≤ Lst} ∑_{h ≤ l} tTrial(l, h)` + (only if no trial is accepted) the fallback
  `tLam d + 2^{n+1} cZ`.

## Deviations

* The degree guard is computed and charged (`leN 2 (Δ − 1)`, `degOKM`, whose values are
  `decide (2 ≤ Δ − 1)` and `decide (DegOK G (Δ − 1))`, `degOKM_val`); the branch itself is a
  `dite` on the same decidable proposition, which provides the proof `DegOK G (Δ − 1)` that
  `portNum` needs (its decision is not charged a second time).
* Each adjacency query of the input graph is charged `size n + 1`.
* The driver runs on the rounded accuracy `accQ ε` (computed once, cost `O(sizeQ(ε)²)`); its
  output equals the driver's output on `ε` (`hcAlgP_accQ`).  The trials recompute
  `accQ (accQ ε) = accQ ε` (cost `O(gridExp(ε)²)` each).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith
open CriticalCounting.Walks.HardCore.Alg (Par Pred)

/-! ## The rounded accuracy -/

/-- `accQ ε = 2^{-gridExp ε}` in the cost model. -/
def accQM (ε : ℚ) : TimeM ℚ := do
  let g ← gridExpM ε
  let p ← pow2Q g
  divQ 1 p

theorem accQM_val (ε : ℚ) : (accQM ε).val = Alg.accQ ε := by
  simp only [accQM, val_bind', gridExpM_val, pow2Q_val, divQ_v, Alg.accQ, one_div]

/-- The time bound of `accQM`. -/
def tAccQ (Se : ℕ) : ℕ := 3 * (Se + 5) ^ 2 + (2 * (Se + 3) + 3) + (Se + 9) ^ 2

theorem accQM_time_le (ε : ℚ) {Se : ℕ} (hε : sizeQ ε ≤ Se) : (accQM ε).time ≤ tAccQ Se := by
  simp only [accQM, time_bind', gridExpM_val, pow2Q_val, divQ, time_charge]
  have h1 := (gridExpM_time_le ε).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left
    (by omega : sizeQ ε + 5 ≤ Se + 5) 2))
  have hg := gridExp_le_sizeQ ε
  have h2 := pow2Q_time (gridExp ε)
  have h3 : (sizeQ 1 + sizeQ ((2 : ℚ) ^ gridExp ε) + 1) ^ 2 ≤ (Se + 9) ^ 2 := by
    rw [sizeQ_one, sizeQ_two_pow]; exact Nat.pow_le_pow_left (by omega) 2
  unfold tAccQ; omega

theorem gridExp_accQ (ε : ℚ) : gridExp (Alg.accQ ε) = gridExp ε := by
  have e : (Alg.accQ ε)⁻¹ = ((2 ^ gridExp ε : ℕ) : ℚ) := by
    unfold Alg.accQ; rw [inv_inv]; push_cast; rfl
  show Nat.clog 2 ⌈(Alg.accQ ε)⁻¹⌉₊ = gridExp ε
  rw [e, Nat.ceil_natCast, Nat.clog_pow 2 _ (by norm_num)]

theorem accQ_accQ (ε : ℚ) : Alg.accQ (Alg.accQ ε) = Alg.accQ ε := by
  show ((2 : ℚ) ^ gridExp (Alg.accQ ε))⁻¹ = Alg.accQ ε
  rw [gridExp_accQ]; rfl

theorem sizeQ_accQ (ε : ℚ) : sizeQ (Alg.accQ ε) = gridExp ε + 2 := by
  unfold Alg.accQ sizeQ
  have e : ((2 : ℚ) ^ gridExp ε)⁻¹ = ((2 ^ gridExp ε : ℕ) : ℚ)⁻¹ := by push_cast; rfl
  rw [e, Rat.inv_natCast_num, Rat.inv_natCast_den, if_neg (by positivity)]
  have h : Int.sign ((2 ^ gridExp ε : ℕ) : ℤ) = 1 := Int.sign_eq_one_of_pos (by positivity)
  rw [h, size_two_pow]
  simp
  omega

theorem ordCap_accQ_n (d n : ℕ) (ε : ℚ) : Alg.ordCap d n (Alg.accQ ε) = Alg.ordCap d n ε := by
  unfold Alg.ordCap; rw [accQ_accQ]

section Driver

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (vl : List V)

theorem ordCap_accQ (ε : ℚ) : Alg.ordCap d (Fintype.card V) (Alg.accQ ε) =
    Alg.ordCap d (Fintype.card V) ε := by
  unfold Alg.ordCap; rw [accQ_accQ]

theorem trialAt_accQ (ε : ℚ) (lh : ℕ × ℕ) :
    Alg.trialAt P vl (Alg.accQ ε) lh = Alg.trialAt P vl ε lh := by
  unfold Alg.trialAt; rw [accQ_accQ]

theorem acceptOrder_accQ (ε : ℚ) : Alg.acceptOrder P vl (Alg.accQ ε) = Alg.acceptOrder P vl ε := by
  unfold Alg.acceptOrder
  rw [ordCap_accQ]
  simp only [trialAt_accQ]

theorem hcAlgP_accQ (ε : ℚ) : Alg.hcAlgP P vl (Alg.accQ ε) = Alg.hcAlgP P vl ε := by
  unfold Alg.hcAlgP
  rw [ordCap_accQ]
  have : Alg.trialAt P vl (Alg.accQ ε) = Alg.trialAt P vl ε := funext (trialAt_accQ P vl ε)
  rw [this]

/-! ## One trial -/

/-- **One trial in the cost model**: round the accuracy, the parameters, the product of the
top ratios (HC-cost-pre's `trialProdM` with the level mirror `lvlStepM`). -/
def trialM (ε : ℚ) (lh : ℕ × ℕ) : TimeM (Option ℚ) := do
  let e ← accQM ε
  let pp ← mkParM d (Fintype.card V) e lh.2 lh.1
  trialProdM P (lvlStepM P) pp vl univ

theorem trialM_val (ε : ℚ) (lh : ℕ × ℕ) : (trialM P vl ε lh).val = Alg.trialAt P vl ε lh := by
  simp only [trialM, val_bind', accQM_val, mkParM_val]
  exact trialProdM_val P (lvlStepM P) _ (fun st t pn => lvlStepM_val P st _ t pn) vl univ

theorem mkPar_M_pos (d n : ℕ) (ε : ℚ) (h l : ℕ) : 1 ≤ (Alg.mkPar d n (Alg.accQ ε) h l).M := by
  unfold Alg.mkPar
  dsimp only
  rw [Nat.one_le_iff_ne_zero, Ne, Nat.ceil_eq_zero, not_le]
  have hθ : 0 < thetaParQ d n (Alg.accQ ε) := by
    unfold thetaParQ; have := Alg.accQ_pos ε; positivity
  have hτ : 0 < tauParQ (thetaParQ d n (Alg.accQ ε)) h := by unfold tauParQ; positivity
  have hR : 0 < RparQ d n l := by unfold RparQ AcoefQ; positivity
  have hζ : 0 < zetaParQ (tauParQ (thetaParQ d n (Alg.accQ ε)) h) (RparQ d n l) := by
    unfold zetaParQ; positivity
  have hJ : (0 : ℚ) < (Sample.J0 d (4 * l) (n + 1) : ℚ) := by
    exact_mod_cast Sample.J0_pos d (4 * l) (n + 1)
  positivity

/-- The time bound of one trial `(l, h)` (`pp = mkPar d n (accQ ε) h l`). -/
def tTrial (V : Type) [Fintype V] (d : ℕ) (Se : ℕ) (ε : ℚ) (l h : ℕ) : ℕ :=
  tAccQ Se + tPar d (Fintype.card V) (gridExp ε + 2) h l +
    Fintype.card V * tDel V d (Alg.mkPar d (Fintype.card V) (Alg.accQ ε) h l).H h
      (TLv V d (Alg.mkPar d (Fintype.card V) (Alg.accQ ε) h l))
      (DgV V d (Alg.mkPar d (Fintype.card V) (Alg.accQ ε) h l))
      (DgV V d (Alg.mkPar d (Fintype.card V) (Alg.accQ ε) h l))
      (NsV V d (Alg.mkPar d (Fintype.card V) (Alg.accQ ε) h l))
      (sizeQ (Alg.mkPar d (Fintype.card V) (Alg.accQ ε) h l).θ) (Fintype.card V)

theorem trialM_time_le (hP : PortInj P) (hd : 2 ≤ d) (hvl : vl.length ≤ Fintype.card V)
    (ε : ℚ) {Se : ℕ} (hε : sizeQ ε ≤ Se) (lh : ℕ × ℕ) :
    (trialM P vl ε lh).time ≤ tTrial V d Se ε lh.1 lh.2 := by
  unfold trialM tTrial
  rw [time_bind', time_bind', accQM_val, mkParM_val]
  have h1 := accQM_time_le ε hε
  have h2 := mkParM_time_le d (Fintype.card V) (Alg.accQ ε) lh.2 lh.1
    (Se := gridExp ε + 2) (le_of_eq (sizeQ_accQ ε))
  set pp := Alg.mkPar d (Fintype.card V) (Alg.accQ ε) lh.2 lh.1 with hpp
  have hS := lvlSpec P hP (by omega) pp (by rw [hpp]; exact mkPar_M_pos d _ ε _ _)
  have h3 := trialProdM_time_le P hd hS (Sθ := sizeQ pp.θ) le_rfl (N := Fintype.card V) vl univ hvl
  have h4 : vl.length * tDel V d pp.H pp.h (TLv V d pp) (DgV V d pp) (DgV V d pp) (NsV V d pp)
      (sizeQ pp.θ) (Fintype.card V) ≤ Fintype.card V * tDel V d pp.H pp.h (TLv V d pp)
      (DgV V d pp) (DgV V d pp) (NsV V d pp) (sizeQ pp.θ) (Fintype.card V) :=
    Nat.mul_le_mul_right _ hvl
  have hh : pp.h = lh.2 := rfl
  rw [hh] at h3 h4
  omega

end Driver

/-! ## The raw-graph algorithm -/

section Raw

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The degree guard `DegOK G d` (all neighbour lists, `n²` adjacency queries). -/
def degOKM (d : ℕ) : TimeM Bool :=
  allL (fun v => do
    let l ← filterL (fun u => charge (decide (G.Adj v u)) (Nat.size n + 1)) (List.finRange n)
    leN l.length (d + 1)) (List.finRange n)

theorem degOKM_val (d : ℕ) : (degOKM G d).val = decide (Alg.DegOK G d) := by
  unfold degOKM Alg.DegOK Alg.nbrList
  simp only [allL_val, val_bind', filterL_val, val_charge, leN_val]
  rw [Bool.eq_iff_iff, List.all_eq_true]
  simp only [List.mem_finRange, decide_eq_true_eq, true_implies]
  exact decide_eq_true_iff.symm

theorem degOKM_time_le (d : ℕ) :
    (degOKM G d).time ≤ n * (n * (Nat.size n + 2) + n + 1 + (Nat.size n + Nat.size (d + 1) + 1)
      + 1) + 1 := by
  unfold degOKM
  refine (allL_time_le _ (c := n * (Nat.size n + 2) + n + 1 + (Nat.size n + Nat.size (d + 1) + 1))
    (fun v => ?_) _).trans (by rw [List.length_finRange])
  rw [time_bind', filterL_time, leN_time]
  have h1 : ((List.finRange n).map fun u => (charge (decide (G.Adj v u)) (Nat.size n + 1)).time).sum
      ≤ n * (Nat.size n + 2) := by
    refine (hc_sum_map_le_mul _ _ (c := Nat.size n + 2) fun u _ => ?_).trans (by simp)
    simp
  have h2 : sizeN ((List.filter (fun u => (charge (decide (G.Adj v u)) (Nat.size n + 1)).val)
      (List.finRange n)).length) ≤ Nat.size n := by
    unfold sizeN; exact size_mono ((List.length_filter_le _ _).trans (by simp))
  rw [filterL_val, List.length_finRange]
  unfold sizeN at h2 ⊢
  omega

/-- **The hard-core algorithm in the cost model** (graph on `Fin n`, degree bound `Δ`). -/
def hcAlgM (Δ : ℕ) (ε : ℚ) : TimeM ℚ := do
  let _ ← subN Δ 1
  let _ ← leN 2 (Δ - 1)
  let _ ← degOKM G (Δ - 1)
  if h : 2 ≤ Δ - 1 ∧ Alg.DegOK G (Δ - 1) then do
    let e ← accQM ε
    hcAlgPM (V := Fin n) (d := Δ - 1) (trialM (Alg.portNum G (Δ - 1) h.2) (Alg.vertList n) e)
      (bruteHCM G (Δ - 1) (Alg.vertList n)) e
  else bruteHCM G (Δ - 1) (Alg.vertList n)

theorem hcAlgM_val (Δ : ℕ) (ε : ℚ) : (hcAlgM G Δ ε).val = Alg.hcAlg G Δ ε := by
  unfold hcAlgM Alg.hcAlg
  rw [val_bind', val_bind', val_bind']
  by_cases h : 2 ≤ Δ - 1 ∧ Alg.DegOK G (Δ - 1)
  · rw [dif_pos h, dif_pos h, val_bind', accQM_val,
      hcAlgPM_val (Alg.portNum G (Δ - 1) h.2) (Alg.vertList n) _ _ _
      (trialM_val _ _ _) (bruteHCM_val G _ _ (Alg.toFinset_vertList n))]
    exact hcAlgP_accQ _ _ ε
  · rw [dif_neg h, dif_neg h]
    exact bruteHCM_val G _ _ (Alg.toFinset_vertList n)

/-- The sum of the trial bounds over all trials of order `≤ Lst`. -/
def TbSum (n d : ℕ) (ε : ℚ) (Lst : ℕ) : ℕ :=
  ∑ l ∈ range (Lst + 1), ∑ h ∈ range (l + 1), tTrial (Fin n) d (gridExp ε + 2) (Alg.accQ ε) l h

/-- The cost of the steps before the driver (degree guard, rounding). -/
def tPre (n Δ Se : ℕ) : ℕ :=
  (Nat.size Δ + Nat.size 1 + 1) + (Nat.size 2 + Nat.size (Δ - 1) + 1) +
    (n * (n * (Nat.size n + 2) + n + 1 + (Nat.size n + Nat.size (Δ - 1 + 1) + 1) + 1) + 1) +
    tAccQ Se

/-- The fallback bound. -/
def tBrute (n d : ℕ) : ℕ := tLam d + 2 ^ (n + 1) * cZ n (lamQ d)

theorem degOK_of_le {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) : Alg.DegOK G (Δ - 1) :=
  Alg.degOK_of_degree_le G fun v => by have := hdeg v; omega

/-- **The time of the algorithm, given the acceptance bound** (the order `Lst` of the accepted
trial, or of the cap when no trial is accepted). -/
theorem hcAlgM_time_le_of_accept {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (ε : ℚ)
    {Lst : ℕ}
    (hacc : (∃ lh, Alg.acceptOrder (Alg.portNum G (Δ - 1) (degOK_of_le G hΔ hdeg)) (Alg.vertList n)
        ε = some lh ∧ lh.1 ≤ Lst) ∨
      (Alg.acceptOrder (Alg.portNum G (Δ - 1) (degOK_of_le G hΔ hdeg)) (Alg.vertList n) ε = none ∧
        Alg.ordCap (Δ - 1) n ε ≤ Lst)) :
    (hcAlgM G Δ ε).time ≤ tPre n Δ (sizeQ ε) +
      tDrv (Δ - 1) n (gridExp ε + 2) (Alg.ordCap (Δ - 1) n ε) (TbSum n (Δ - 1) ε Lst) +
      (if Alg.acceptOrder (Alg.portNum G (Δ - 1) (degOK_of_le G hΔ hdeg)) (Alg.vertList n) ε = none
        then tBrute n (Δ - 1) else 0) := by
  have hd : 2 ≤ Δ - 1 := by omega
  have hok := degOK_of_le G hΔ hdeg
  set P := Alg.portNum G (Δ - 1) hok with hPdef
  unfold hcAlgM
  rw [time_bind', time_bind', time_bind', dif_pos ⟨hd, hok⟩, time_bind', accQM_val]
  have h1 := degOKM_time_le G (Δ - 1)
  have h2 := accQM_time_le ε (le_refl (sizeQ ε))
  have hPortInj := Alg.portInj_portNum G (Δ - 1) hok
  -- the driver on `e = accQ ε`
  have hdrv := hcAlgPM_time_le_of_accept P (Alg.vertList n) (Alg.accQ ε) (trialM P (Alg.vertList n)
    (Alg.accQ ε)) (bruteHCM G (Δ - 1) (Alg.vertList n)) (trialM_val P (Alg.vertList n) _)
    (Se := gridExp ε + 2) (Lst := Lst) (Tb := TbSum n (Δ - 1) ε Lst) (TB := tBrute n (Δ - 1))
    (le_of_eq (sizeQ_accQ ε)) (fun lh hlh hl => ?_) (fun _ => ?_) ?_
  · rw [Fintype.card_fin, ordCap_accQ_n, acceptOrder_accQ] at hdrv
    have e1 : (leN 2 (Δ - 1)).time = Nat.size 2 + Nat.size (Δ - 1) + 1 := rfl
    have e2 : (subN Δ 1).time = Nat.size Δ + Nat.size 1 + 1 := rfl
    have hX : (hcAlgPM (V := Fin n) (d := Δ - 1) (trialM (Alg.portNum G (Δ - 1)
        (⟨hd, hok⟩ : 2 ≤ Δ - 1 ∧ Alg.DegOK G (Δ - 1)).2) (Alg.vertList n) (Alg.accQ ε))
        (bruteHCM G (Δ - 1) (Alg.vertList n)) (Alg.accQ ε)).time =
        (hcAlgPM (V := Fin n) (d := Δ - 1) (trialM P (Alg.vertList n) (Alg.accQ ε))
        (bruteHCM G (Δ - 1) (Alg.vertList n)) (Alg.accQ ε)).time := rfl
    rw [hX]
    unfold tPre
    omega
  · -- every executed trial
    rw [Fintype.card_fin, ordCap_accQ_n] at hlh
    have hL1 : 1 ≤ Alg.ordCap (Δ - 1) n ε := by have := Alg.le_ordCap (Δ - 1) n ε; omega
    obtain ⟨-, hhl, -⟩ := Alg.mem_trialList hL1 hlh
    refine (trialM_time_le P (Alg.vertList n) hPortInj hd (by simp [Alg.vertList])
      (Alg.accQ ε) (le_of_eq (sizeQ_accQ ε)) lh).trans ?_
    unfold TbSum
    have hmem1 : lh.1 ∈ range (Lst + 1) := mem_range.mpr (by omega)
    have hmem2 : lh.2 ∈ range (lh.1 + 1) := mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => ∑ h ∈ range (l + 1),
      tTrial (Fin n) (Δ - 1) (gridExp ε + 2) (Alg.accQ ε) l h) (fun _ _ => Nat.zero_le _) hmem1)
    exact Finset.single_le_sum (f := fun h => tTrial (Fin n) (Δ - 1) (gridExp ε + 2)
      (Alg.accQ ε) lh.1 h) (fun _ _ => Nat.zero_le _) hmem2
  · -- the fallback
    have := bruteHCM_time_le G (Δ - 1) (Alg.vertList n) (Alg.toFinset_vertList n)
    simpa [Alg.vertList, tBrute] using this
  · rw [Fintype.card_fin, acceptOrder_accQ, ordCap_accQ_n]
    exact hacc

end Raw

end CriticalCounting.Walks.Cost
