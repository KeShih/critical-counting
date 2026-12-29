import CriticalCounting.Walks.Cost.HCTrialTime

/-!
# Walks/Cost/HCDriver: the cost of the driver (trials up to acceptance, then the fallback)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3:

> Put `θ = ε/(16Δ(n+2)²)`. Try `l = 1, 2, 4, …`, and for each `l` try `1 ≤ h ≤ l`. …
> This proves the deterministic quasipolynomial bound given Proposition 3.1.

and the driver of `Walks/HardCore/AlgMain.lean` (`Alg.hcAlgP`): the first accepted trial in
`Alg.trialList L` (`L = Alg.ordCap d n ε`), else the exact value `bruteHC` (fallback).

## Results

* `findSomeL` (`List.findSome?` with a monadic function): `findSomeL_val`; the exact time of a
  search that stops at an accepted element (`findSomeL_time_prefix`) and the crude bound
  (`findSomeL_time_le`).
* `ordCapM` (`= Alg.ordCap`), with `ordCapM_time_le`.
* **`hcAlgPM`** (`= Alg.hcAlgP` when its trial and fallback arguments mirror `Alg.trialAt` and
  `bruteHC`; **`hcAlgPM_val`**).
* `trialList_sorted`: the orders of the trials are nondecreasing along `Alg.trialList L`, so every
  trial executed before the accepted one has order at most the accepted order.
* **`hcAlgPM_time_le_of_some`** (accepted case): if the accepted trial has order `≤ Lst` and
  every trial of order `≤ Lst` costs at most `Tb`, then `time ≤ tDrv = tOrdCap + |trialList L|
  (size L + 1) + 1 + |trialList L| (Tb + 1) + 1`.  Only the trials up to the accepted one are
  executed, all of order `≤ Lst`, so only `Tb` is charged for each; their number is bounded
  crudely by `|trialList L| ≤ (log₂ L + 1) L` (`length_trialList_le`), not by the exact count.
  **No fallback cost appears.**
* **`hcAlgPM_time_le_of_none`** (fallback case): no trial accepted and `L ≤ Lst`: `time ≤ tDrv +
  TB`, where `TB` bounds the fallback.  Whenever `L ≤ Lst` (accepted or not), `n + 2 ≤ L ≤ Lst`
  (`card_add_two_le_of_ordCap_le`), so a fallback cost `2^n·poly(n)` is at most
  `2^Lst·poly(Lst)`.  This is quasipolynomial in `(n+2)/ε` only once `Lst` is instantiated by the
  order bound of Proposition 3.1, `Lst = L(n, ε) = poly(log((n+2)/ε))` (not done here).
* **`hcAlgPM_time_le_of_accept`** (the composition theorem, deliverables 2–3 with explicit
  hypotheses): both cases at once, `time ≤ tDrv + (if acceptOrder = none then TB else 0)`; the
  fallback bound `hTB` is only assumed when `acceptOrder = none`.  The hypothesis `hacc` (a trial
  of order `≤ Lst` accepted, or none accepted and `L ≤ Lst`) is what Proposition 3.1 must deliver
  through HC-complete and HC-alg (not yet available: HC-complete's `trial_accepted` is about the
  exact analysis objects, `Alg.acceptOrder` about the computed ones).

## Deviations / remaining

* The trial is an abstract monadic function with a value hypothesis (`htv`); its time is bounded
  by `trialProdM_time_le` (`HCTrialTime.lean`) given the level-step interface `LevelSpec`.  The
  concrete trial (`trialM`, with the parameter mirror `mkParM` of `HCPar.lean`) and fallback
  (`bruteHCM`, `HCBrute.lean`) are supplied in `HCAlgM.lean`.
* The fallback is an abstract monadic value with value hypothesis (`hbv`) and time bound `TB`.
* Cost convention: `n = Fintype.card V` is given as input to `hcAlgPM` (not charged); in the
  raw-graph algorithm `Alg.hcAlg` on `Fin n` it is the input size.
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith

/-! ## Monadic `findSome?` -/

section Find

variable {α β : Type}

/-- `List.findSome?` with a monadic function, one structural step per visited cell. -/
def findSomeL (f : α → TimeM (Option β)) : List α → TimeM (Option β)
  | [] => charge none 1
  | a :: l => do
    let r ← f a
    match r with
    | some b => charge (some b) 1
    | none => do
      let s ← findSomeL f l
      charge s 1

theorem findSomeL_val (f : α → TimeM (Option β)) :
    ∀ l : List α, (findSomeL f l).val = l.findSome? fun a => (f a).val
  | [] => rfl
  | a :: l => by
    rw [List.findSome?_cons]
    simp only [findSomeL, val_bind']
    rcases (f a).val with _ | b
    · simp only [val_bind', val_charge]; exact findSomeL_val f l
    · rfl

theorem findSomeL_time_le (f : α → TimeM (Option β)) :
    ∀ l : List α, (findSomeL f l).time ≤ (l.map fun a => (f a).time).sum + l.length + 1
  | [] => by simp [findSomeL]
  | a :: l => by
    simp only [findSomeL, time_bind', List.map_cons, List.sum_cons, List.length_cons]
    have ih := findSomeL_time_le f l
    rcases (f a).val with _ | b
    · simp only [time_bind', time_charge]; omega
    · simp only [time_charge]; omega

/-- The exact time of a search that stops at the first accepted element. -/
theorem findSomeL_time_prefix (f : α → TimeM (Option β)) :
    ∀ (as : List α) (a : α) (bs : List α), (∀ x ∈ as, (f x).val = none) → (f a).val.isSome →
      (findSomeL f (as ++ a :: bs)).time = (as.map fun x => (f x).time).sum + (f a).time +
        as.length + 1
  | [], a, bs, _, ha => by
    simp only [List.nil_append, findSomeL, time_bind', List.map_nil, List.sum_nil,
      List.length_nil]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ha
    rw [hb]
    simp
  | x :: as, a, bs, hx, ha => by
    simp only [List.cons_append, findSomeL, time_bind', List.map_cons, List.sum_cons,
      List.length_cons]
    rw [hx x List.mem_cons_self]
    simp only [time_bind', time_charge]
    rw [findSomeL_time_prefix f as a bs (fun y hy => hx y (List.mem_cons_of_mem x hy)) ha]
    omega

end Find

/-! ## The order cap -/

/-- `Alg.ordCap d n ε = n + 2 + gridExp (θ)`, `θ = accQ ε / (16(d+1)(n+2)²)`. -/
def ordCapM (d n : ℕ) (ε : ℚ) : TimeM ℕ := do
  let e ← gridExpM ε
  let B ← pow2Q e
  let a ← divQ 1 B
  let N ← charge (16 * (d + 1) * (n + 2) ^ 2) (3 * (Nat.size (16 * (d + 1) * (n + 2) ^ 2) + 1) ^ 2)
  let c ← castQ N
  let θ ← divQ a c
  let g ← gridExpM θ
  addN (n + 2) g

@[simp] theorem ordCapM_val (d n : ℕ) (ε : ℚ) : (ordCapM d n ε).val = Alg.ordCap d n ε := by
  simp only [ordCapM, val_bind', gridExpM_val, pow2Q_val, divQ_v, val_charge, castQ_v, addN_v,
    Alg.ordCap, Alg.accQ, thetaParQ, one_div]
  push_cast
  ring_nf

/-- The time bound of `ordCap` (`sizeQ ε ≤ Se`, `X = size (16(d+1)(n+2)²)`). -/
def tOrdCap (Se X n : ℕ) : ℕ :=
  3 * (Se + 5) ^ 2 + (2 * (Se + 3) + 3) + (Se + 9) ^ 2 + 3 * (X + 1) ^ 2 + (X + 1) +
    (Se + X + 9) ^ 2 + 3 * (Se + X + 13) ^ 2 + (Nat.size (n + 2) + Se + X + 15)

theorem ordCapM_time_le (d n : ℕ) (ε : ℚ) {Se : ℕ} (hε : sizeQ ε ≤ Se) :
    (ordCapM d n ε).time ≤ tOrdCap Se (Nat.size (16 * (d + 1) * (n + 2) ^ 2)) n := by
  simp only [ordCapM, time_bind', gridExpM_val, pow2Q_val, divQ_v, val_charge, castQ_v,
    time_charge]
  set X := Nat.size (16 * (d + 1) * (n + 2) ^ 2) with hX
  have he := gridExp_le_sizeQ ε
  have h1 := gridExpM_time_le ε
  have h1' : 3 * (sizeQ ε + 5) ^ 2 ≤ 3 * (Se + 5) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have h2 := pow2Q_time (gridExp ε)
  have hB := sizeQ_two_pow (gridExp ε)
  have h3 : (divQ 1 ((2 : ℚ) ^ gridExp ε)).time ≤ (Se + 9) ^ 2 := by
    show (sizeQ 1 + sizeQ ((2 : ℚ) ^ gridExp ε) + 1) ^ 2 ≤ _
    rw [sizeQ_one]; exact Nat.pow_le_pow_left (by omega) 2
  have ha := sizeQ_div_le 1 ((2 : ℚ) ^ gridExp ε)
  rw [sizeQ_one] at ha
  have hc := sizeQ_natCast (16 * (d + 1) * (n + 2) ^ 2)
  have h4 : (castQ (16 * (d + 1) * (n + 2) ^ 2)).time ≤ X + 1 := le_of_eq rfl
  have h5 : (divQ (1 / (2 : ℚ) ^ gridExp ε) ((16 * (d + 1) * (n + 2) ^ 2 : ℕ) : ℚ)).time ≤
      (Se + X + 9) ^ 2 := by
    show (sizeQ (1 / (2 : ℚ) ^ gridExp ε) + sizeQ ((16 * (d + 1) * (n + 2) ^ 2 : ℕ) : ℚ) + 1) ^ 2
      ≤ _
    exact Nat.pow_le_pow_left (by omega) 2
  have hθ := sizeQ_div_le (1 / (2 : ℚ) ^ gridExp ε) ((16 * (d + 1) * (n + 2) ^ 2 : ℕ) : ℚ)
  have h6 := gridExpM_time_le (1 / (2 : ℚ) ^ gridExp ε / ((16 * (d + 1) * (n + 2) ^ 2 : ℕ) : ℚ))
  have h6' : 3 * (sizeQ (1 / (2 : ℚ) ^ gridExp ε / ((16 * (d + 1) * (n + 2) ^ 2 : ℕ) : ℚ)) + 5) ^ 2
      ≤ 3 * (Se + X + 13) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have hg := gridExp_le_sizeQ (1 / (2 : ℚ) ^ gridExp ε / ((16 * (d + 1) * (n + 2) ^ 2 : ℕ) : ℚ))
  have h7 : (addN (n + 2) (gridExp (1 / (2 : ℚ) ^ gridExp ε /
      ((16 * (d + 1) * (n + 2) ^ 2 : ℕ) : ℚ)))).time ≤ Nat.size (n + 2) + Se + X + 15 := by
    show sizeN (n + 2) + sizeN _ + 1 ≤ _
    have := size_le_self (gridExp (1 / (2 : ℚ) ^ gridExp ε / ((16 * (d + 1) * (n + 2) ^ 2 : ℕ) : ℚ)))
    unfold sizeN; omega
  unfold tOrdCap
  omega

/-! ## The driver -/

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (vl : List V)

/-- **The driver** with a monadic trial and a monadic fallback. -/
def hcAlgPM (trialM : ℕ × ℕ → TimeM (Option ℚ)) (bruteM : TimeM ℚ) (ε : ℚ) : TimeM ℚ := do
  let L ← ordCapM d (Fintype.card V) ε
  let tl ← charge (Alg.trialList L) ((Alg.trialList L).length * (Nat.size L + 1) + 1)
  let r ← findSomeL trialM tl
  match r with
  | some z => pure z
  | none => bruteM

theorem hcAlgPM_val (ε : ℚ) (trialM : ℕ × ℕ → TimeM (Option ℚ)) (bruteM : TimeM ℚ)
    (htv : ∀ lh, (trialM lh).val = Alg.trialAt P vl ε lh) (hbv : bruteM.val = Alg.bruteHC G d) :
    (hcAlgPM (V := V) (d := d) trialM bruteM ε).val = Alg.hcAlgP P vl ε := by
  simp only [hcAlgPM, val_bind', ordCapM_val, val_charge, findSomeL_val, Alg.hcAlgP]
  have e : (fun a => (trialM a).val) = Alg.trialAt P vl ε := funext htv
  rw [e]
  rcases (Alg.trialList (Alg.ordCap d (Fintype.card V) ε)).findSome? (Alg.trialAt P vl ε) with
    _ | z
  · exact hbv
  · rfl

/-- The orders of the trials are nondecreasing along the trial list. -/
theorem trialList_sorted (L : ℕ) : (Alg.trialList L).Pairwise fun a b => a.1 ≤ b.1 := by
  unfold Alg.trialList
  rw [List.pairwise_flatMap]
  refine ⟨fun l _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun _ => le_refl _) List.pairwise_lt_range
  · unfold Alg.ordList
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {a b} hab => ?_) List.pairwise_lt_range
    intro x hx y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    exact Nat.pow_le_pow_right (by norm_num) hab.le

theorem length_trialList_le {L : ℕ} (hL : 1 ≤ L) :
    (Alg.trialList L).length ≤ (Nat.log 2 L + 1) * L := by
  unfold Alg.trialList
  rw [List.length_flatMap]
  have : ∀ l ∈ Alg.ordList L, ((List.range l).map fun i => (l, l - i)).length ≤ L := by
    intro l hl
    unfold Alg.ordList at hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    rw [List.mem_range] at hj
    simp only [List.length_map, List.length_range]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  refine (hc_sum_map_le_mul _ _ this).trans ?_
  unfold Alg.ordList
  simp

/-- The time bound of the driver without the fallback: the order cap, building the trial list,
and the search through it, every executed trial charged `Tb` (`|trialList L|` is a crude count of
the executed trials). -/
def tDrv (d n Se L Tb : ℕ) : ℕ :=
  tOrdCap Se (Nat.size (16 * (d + 1) * (n + 2) ^ 2)) n +
    ((Alg.trialList L).length * (Nat.size L + 1) + 1) + ((Alg.trialList L).length * (Tb + 1) + 1)

/-- **The accepted case**: if the accepted trial has order `≤ Lst`, then every executed trial
(those before it in `trialList`, and it) has order `≤ Lst` (`trialList_sorted`), so costs `≤ Tb`;
the fallback is never run and contributes nothing. -/
theorem hcAlgPM_time_le_of_some (ε : ℚ) (trialM : ℕ × ℕ → TimeM (Option ℚ)) (bruteM : TimeM ℚ)
    (htv : ∀ lh, (trialM lh).val = Alg.trialAt P vl ε lh) {Se Lst Tb : ℕ}
    (hε : sizeQ ε ≤ Se)
    (hT : ∀ lh ∈ Alg.trialList (Alg.ordCap d (Fintype.card V) ε), lh.1 ≤ Lst →
      (trialM lh).time ≤ Tb)
    {lh₀ : ℕ × ℕ} (hsome : Alg.acceptOrder P vl ε = some lh₀) (hle : lh₀.1 ≤ Lst) :
    (hcAlgPM (V := V) (d := d) trialM bruteM ε).time ≤
      tDrv d (Fintype.card V) Se (Alg.ordCap d (Fintype.card V) ε) Tb := by
  simp only [hcAlgPM, time_bind', ordCapM_val, val_charge, time_charge, findSomeL_val]
  have h0 := ordCapM_time_le d (Fintype.card V) ε hε
  unfold tDrv
  set L := Alg.ordCap d (Fintype.card V) ε with hL
  have e : (fun a => (trialM a).val) = Alg.trialAt P vl ε := funext htv
  rw [e]
  obtain ⟨hacc0, as, bs, hsplit, hrej⟩ := (Alg.acceptOrder_eq_some_iff P vl ε lh₀).mp hsome
  rw [← hL] at hsplit
  have hsort := trialList_sorted L
  rw [hsplit, List.pairwise_append] at hsort
  have hmem0 : lh₀ ∈ Alg.trialList L := by rw [hsplit]; simp
  have hft := findSomeL_time_prefix trialM as lh₀ bs (fun x hx => by rw [htv]; exact hrej x hx)
    (by rw [htv]; exact hacc0)
  rw [← hsplit] at hft
  have has : (as.map fun x => (trialM x).time).sum ≤ as.length * Tb := by
    refine hc_sum_map_le_mul as _ fun x hx => hT x (by rw [hsplit]; simp [hx]) ?_
    exact (hsort.2.2 x hx lh₀ List.mem_cons_self).trans hle
  have h0' := hT lh₀ hmem0 hle
  have hlen : as.length + 1 ≤ (Alg.trialList L).length := by rw [hsplit]; simp
  have hlenT := Nat.mul_le_mul_right (Tb + 1) hlen
  rcases hfs : (Alg.trialList L).findSome? (Alg.trialAt P vl ε) with _ | z
  · exfalso
    rw [List.findSome?_eq_none_iff] at hfs
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hacc0
    rw [hfs lh₀ hmem0] at hz
    cases hz
  · simp only [time_pure]
    rw [Nat.succ_mul] at hlenT
    have e1 : as.length * (Tb + 1) = as.length * Tb + as.length := by ring
    omega

/-- **The fallback case**: no trial is accepted; every trial of `trialList L` is executed (each of
order `≤ L ≤ Lst`, so costing `≤ Tb`), then the fallback (`≤ TB`).  Since `L ≤ Lst`,
`n + 2 ≤ L ≤ Lst` (`card_add_two_le_of_ordCap_le`), so a fallback cost `2^n·poly(n)` is at most
`2^Lst·poly(Lst)`: a function of `Lst` alone (quasipolynomial in `(n+2)/ε` once
`Lst = poly(log((n+2)/ε))`). -/
theorem hcAlgPM_time_le_of_none (ε : ℚ) (trialM : ℕ × ℕ → TimeM (Option ℚ)) (bruteM : TimeM ℚ)
    (htv : ∀ lh, (trialM lh).val = Alg.trialAt P vl ε lh) {Se Lst Tb TB : ℕ}
    (hε : sizeQ ε ≤ Se)
    (hT : ∀ lh ∈ Alg.trialList (Alg.ordCap d (Fintype.card V) ε), lh.1 ≤ Lst →
      (trialM lh).time ≤ Tb)
    (hnone : Alg.acceptOrder P vl ε = none) (hLle : Alg.ordCap d (Fintype.card V) ε ≤ Lst)
    (hTB : bruteM.time ≤ TB) :
    (hcAlgPM (V := V) (d := d) trialM bruteM ε).time ≤
      tDrv d (Fintype.card V) Se (Alg.ordCap d (Fintype.card V) ε) Tb + TB := by
  simp only [hcAlgPM, time_bind', ordCapM_val, val_charge, time_charge, findSomeL_val]
  have h0 := ordCapM_time_le d (Fintype.card V) ε hε
  unfold tDrv
  set L := Alg.ordCap d (Fintype.card V) ε with hL
  have e : (fun a => (trialM a).val) = Alg.trialAt P vl ε := funext htv
  rw [e]
  have hL1 : 1 ≤ L := by have := Alg.le_ordCap d (Fintype.card V) ε; omega
  rw [Alg.acceptOrder_eq_none_iff, ← hL] at hnone
  have hft := findSomeL_time_le trialM (Alg.trialList L)
  have hall : ((Alg.trialList L).map fun x => (trialM x).time).sum ≤
      (Alg.trialList L).length * Tb :=
    hc_sum_map_le_mul _ _ fun x hx => hT x hx
      ((Alg.mem_trialList hL1 hx).2.2.trans hLle)
  have hfs : (Alg.trialList L).findSome? (Alg.trialAt P vl ε) = none :=
    List.findSome?_eq_none_iff.mpr hnone
  rw [hfs]
  simp only
  have e2 : (Alg.trialList L).length * (Tb + 1) =
      (Alg.trialList L).length * Tb + (Alg.trialList L).length := by ring
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- If the order cap is at most `Lst`, then `n + 2 ≤ Lst` (`Alg.le_ordCap`).  This is used in the
fallback case of the composition theorem (where `ordCap ≤ Lst` is assumed), but it does not use
`acceptOrder = none`.  It bounds a fallback cost `2^n·poly(n)` by `2^Lst·poly(Lst)`; that is
quasipolynomial in `(n+2)/ε` only when `Lst = L(n, ε) = poly(log((n+2)/ε))` (Proposition 3.1's
order bound, not instantiated here). -/
theorem card_add_two_le_of_ordCap_le {ε : ℚ} {Lst : ℕ}
    (hLle : Alg.ordCap d (Fintype.card V) ε ≤ Lst) : Fintype.card V + 2 ≤ Lst :=
  (Alg.le_ordCap d (Fintype.card V) ε).trans hLle

/-- **The composition theorem** (deliverables 2–3 with the missing pieces as hypotheses).  The
fallback cost `TB` enters only when no trial is accepted (the `if`), and its bound `hTB` is only
required in that case. -/
theorem hcAlgPM_time_le_of_accept (ε : ℚ) (trialM : ℕ × ℕ → TimeM (Option ℚ)) (bruteM : TimeM ℚ)
    (htv : ∀ lh, (trialM lh).val = Alg.trialAt P vl ε lh) {Se Lst Tb TB : ℕ}
    (hε : sizeQ ε ≤ Se)
    (hT : ∀ lh ∈ Alg.trialList (Alg.ordCap d (Fintype.card V) ε), lh.1 ≤ Lst →
      (trialM lh).time ≤ Tb)
    (hTB : Alg.acceptOrder P vl ε = none → bruteM.time ≤ TB)
    (hacc : (∃ lh₀, Alg.acceptOrder P vl ε = some lh₀ ∧ lh₀.1 ≤ Lst) ∨
      (Alg.acceptOrder P vl ε = none ∧ Alg.ordCap d (Fintype.card V) ε ≤ Lst)) :
    (hcAlgPM (V := V) (d := d) trialM bruteM ε).time ≤
      tDrv d (Fintype.card V) Se (Alg.ordCap d (Fintype.card V) ε) Tb +
        (if Alg.acceptOrder P vl ε = none then TB else 0) := by
  rcases hacc with ⟨lh₀, hsome, hle⟩ | ⟨hnone, hLle⟩
  · rw [hsome, if_neg (by simp), add_zero]
    exact hcAlgPM_time_le_of_some P vl ε trialM bruteM htv hε hT hsome hle
  · rw [if_pos hnone]
    exact hcAlgPM_time_le_of_none P vl ε trialM bruteM htv hε hT hnone hLle (hTB hnone)

end CriticalCounting.Walks.Cost
