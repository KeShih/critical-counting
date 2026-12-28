import CritFPTAS.engaDefsDamp

/-!
# enga node `dampQM_time_of_engine` (Node DM-TIME-OV, v1)

Frozen statement: `lean/CritFPTAS/DampQNodes.lean:77`, theorem
`CritFPTAS.DampQ.dampQM_time_of_engine` (v1; replaces the v0 node `dampQM_time_le_node`); its type is
`P_dampQM_time_of_engine` (`engaDefsDamp.lean:463`). Proved here as `N.dampQM_time_of_engine_proof`
(the frozen statement verbatim) and `N.dampQM_time_of_engine : P_dampQM_time_of_engine`, with **no
assumed node** (`may_assume = []`).

Source (the frozen docstring, quoting COMPUTABLE-SIMPLIFIED.md §3 Step 3 and the v0 node): "The DAMP
mirror runs in time polynomial in `|vs| + |V| + n` (fixed `d`): `|vs|` adjacency tests, at most `|vs|`
engine runs …, the fold of `min` on rationals of size `≤ (n−1+d+M+size(d+1)+2)^C` (`engA_size_le`)
and one rounding."

## Proof

All bounds are first proved against one abstract scale `Z ≥ 2` that dominates the atoms
(`d + 2`, `n + 1`, `|vs|`, `gT V d`, and the engine time `hT`), as `c · Z²` per piece:

* `nbrListM`: `d` slot lookups and `≤ d` membership tests (`flatMapL_time_le`);
* `dampStartM`: `nbrListM`, `addN`, `castQ`, `divQ`, and a `mapL` of `pure` over `≤ d + 1`
  neighbours (`nbrList_length_le`);
* `dampMM`: four `mulN` and one `addN` (`size_mul_le`, `size_le_self`);
* `dampHatXM`: the above, the engine (`≤ Z` by `hT`), `addN castQ mulN castQ divQ mulQ`;
* the size of the **mirror's** engine output is bounded by the engine's **time**
  (`sizeQ_engAM_val_le`): the last operation of `engAM` is a `sumL`, whose last charge
  `addQ x s` costs `(sizeQ x + sizeQ s + 1)²` and outputs a rational of size
  `≤ 2(sizeQ x + sizeQ s) + 1` (`sizeQ_add_le`). So the proof needs neither `engAM_val` (an open
  node, not in `may_assume`) nor the size hypothesis `hB`, which is therefore unused;
* the fold of `min` (`foldlL`) over `≤ |vs|` neighbours with the invariant
  `sizeQ acc ≤ 6Z` (`foldlL_time_le_inv`, `foldlL_val_inv`): each step is one `dampHatXM` and one
  `ltQ`;
* `dampRoundUpM`: `addN castQ mulQ mulQ addQ ceilQ castQ divQ ltQ` (`size_ceil_le`, `sizeQ_add_le`,
  `sizeQ_mul_le`, `sizeQ_div_le`).

Altogether `(dampQM vs P n v).time ≤ 10000 · Z³` (`dampQM_time_core`). Then
`Z = (20 B⁴)^(CA+1)` with `B = |vs| + |V| + n + d + 2` dominates every atom (in particular the base
of `hT` is `≤ 20 B⁴`, using `card (DSt V) = |V|² + 2`), and `B ≤ (d + 1) N` with
`N = |vs| + |V| + n + 2 ≥ 2`; the constant `K = 10000 · 20^{3(CA+1)} · (d+1)^{12(CA+1)}` is absorbed
by `K ≤ N^K`. So `C = K + 12(CA + 1)`.

## Reuse

* previous project (`Ising/Cost/TimeM.lean`): `time_bind`, `val_bind`, `time_pure`, `val_pure`,
  `time_charge`, `val_charge`, `addN`, `mulN`, `castQ`, `divQ`, `mulQ`, `addQ`, `ceilQ`, `ltQ`,
  `ltQ_val`, `ltQ_time`, `sumL`, `sizeN`, `sizeQ_natCast`, `sizeQ_one`, `sizeQ_add_le`,
  `sizeQ_mul_le`, `sizeQ_div_le`, `size_ceil_le`, `size_le_self`, `size_mul_le`, `size_one`,
  `filterL_val`, `mapL_time`;
* previous project (`Walks/Cost/HCBase.lean`): `foldlL`, `flatMapL_time_le`, `filterL_time_le`
  (and the proof pattern of `foldlL_time_le`, adapted to an invariant);
* `CritFPTAS` (`engaDefsDamp.lean`): `nbrListM_val`, `nbrList_length_le`, `dampStartM_val`,
  `dampMM_val`, `adjGSM_time`; (`EngAKernel.lean`): `slotM_time`, `slotM_val`, `memSM_time`,
  `memSM_val`, `gT`;
* Mathlib/core: `Fintype.card_congr`, `Fintype.card_option`, `Fintype.card_prod`,
  `List.length_filter_le`, `List.length_map`, `Nat.pow_le_pow_left`, `Nat.pow_le_pow_right`,
  `Nat.le_self_pow`, `Nat.lt_two_pow_self`, `pow_add`, `mul_pow`.
-/

namespace CritFPTAS.DampQ.N

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.EngA CritFPTAS.DampQ

/-! ## Generic facts -/

private theorem dqt_sq_le {x c Z : ℕ} (h : x ≤ c * Z) : x ^ 2 ≤ (c * c) * Z ^ 2 := by
  calc x ^ 2 ≤ (c * Z) ^ 2 := Nat.pow_le_pow_left h 2
    _ = (c * c) * Z ^ 2 := by ring

private theorem dqt_le_pow {N : ℕ} (hN : 2 ≤ N) (K : ℕ) : K ≤ N ^ K :=
  (Nat.lt_two_pow_self (n := K)).le.trans (Nat.pow_le_pow_left hN K)

/-- The size of a `sumL` result is bounded by its time (its last charge is an `addQ`). -/
private theorem dqt_sizeQ_sumL_val_le {α : Type} (f : α → TimeM ℚ) (l : List α) :
    sizeQ (sumL f l).val ≤ 2 * (sumL f l).time + 1 := by
  cases l with
  | nil => simp [sumL]
  | cons a l =>
    simp only [sumL, val_bind, time_bind, addQ, val_charge, time_charge]
    have h := sizeQ_add_le (f a).val (sumL f l).val
    have h2 := Nat.le_self_pow (n := 2) (by norm_num)
      (sizeQ (f a).val + sizeQ (sumL f l).val + 1)
    omega

/-- **The size of the engine mirror's output is bounded by its time.** -/
theorem sizeQ_engAM_val_le {U X : Type} [DecidableEq U] [DecidableEq X] (I : Inst U X)
    (nextM : U → Fin I.L → TimeM U) (arrM : U → Fin I.L → TimeM (Option X))
    (ersM : U → Fin I.L → TimeM (List X)) (wtM : ℕ → U → Fin I.L → TimeM ℚ)
    (finM : U → TimeM ℚ) (ceU ceX M : ℕ) (start : List (Rec U X)) :
    sizeQ (engAM I nextM arrM ersM wtM finM ceU ceX M start).val ≤
      2 * (engAM I nextM arrM ersM wtM finM ceU ceX M start).time + 1 := by
  unfold engAM
  simp only [val_bind, time_bind]
  refine (dqt_sizeQ_sumL_val_le _ _).trans ?_
  omega

/-- `foldlL_time_le` (HCBase) with an invariant of the accumulator. -/
theorem foldlL_time_le_inv {α β : Type} (f : β → α → TimeM β) (S : β → Prop) {c : ℕ}
    (hS : ∀ b a, S b → S (f b a).val) (hc : ∀ b a, S b → (f b a).time ≤ c) :
    ∀ (b : β) (l : List α), S b → (foldlL f b l).time ≤ l.length * (c + 1) + 1
  | b, [], _ => by simp [foldlL]
  | b, a :: l, hb => by
    simp only [foldlL, time_bind, time_charge, List.length_cons]
    have h1 := hc b a hb
    have h2 := foldlL_time_le_inv f S hS hc ((f b a).val) l (hS b a hb)
    rw [Nat.succ_mul]; omega

/-- The invariant holds for the value of the fold. -/
theorem foldlL_val_inv {α β : Type} (f : β → α → TimeM β) (S : β → Prop)
    (hS : ∀ b a, S b → S (f b a).val) : ∀ (b : β) (l : List α), S b → S (foldlL f b l).val
  | _, [], hb => hb
  | b, a :: l, hb => by
    simp only [foldlL, val_bind, val_charge]
    exact foldlL_val_inv f S hS _ l (hS b a hb)

/-- A `mapL` with a `pure` body costs one step per cell. -/
private theorem dqt_mapL_pure_time {α β : Type} (g : α → β) (l : List α) :
    (mapL (fun a => (pure (g a) : TimeM β)) l).time = l.length + 1 := by
  rw [mapL_time]; simp

/-! ## The pieces of the DAMP mirror -/

section Damp

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

theorem nbrListM_time_le (P : DirectedProblem V d) (v x0 : V) :
    (nbrListM P v x0).time ≤ d * (2 * gT V d + 1) + 1 := by
  unfold nbrListM
  simp only [time_bind, time_pure, Nat.add_zero]
  refine le_trans (flatMapL_time_le _ (c := 2 * gT V d) (fun j => ?_) _) ?_
  · simp only [time_bind, slotM_time, slotM_val]
    cases P.slots v (some x0) j with
    | none => simp only [time_pure]; omega
    | some z =>
      simp only [time_bind, memSM_time, memSM_val]
      by_cases hz : z ∈ P.S <;> simp [hz] <;> omega
  · simp [List.length_finRange]

theorem dampStartM_time_le (P : DirectedProblem V d) (v x0 : V) {Z : ℕ} (hZ : 2 ≤ Z)
    (hZd : d + 2 ≤ Z) (hG : gT V d ≤ Z) : (dampStartM P v x0).time ≤ 20 * Z ^ 2 := by
  unfold dampStartM
  simp only [time_bind, addN, castQ, divQ, time_charge, val_charge, sizeN, nbrListM_val,
    sizeQ_one, sizeQ_natCast, size_one, dqt_mapL_pure_time]
  have h1 := nbrListM_time_le P v x0
  have h2 := nbrList_length_le P v x0
  have h3 : d * (2 * gT V d + 1) ≤ Z * (2 * Z + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : Z * (2 * Z + 1) = 2 * Z ^ 2 + Z := by ring
  have hs1 := size_le_self d
  have hs2 := size_le_self (d + 1)
  have h5 : (2 + ((d + 1).size + 1) + 1) ^ 2 ≤ (3 * 3) * Z ^ 2 := dqt_sq_le (by omega)
  have hZ2 : 2 * Z ≤ Z ^ 2 := by nlinarith
  omega

theorem dampMM_time_le (n : ℕ) {Z : ℕ} (hZ : 2 ≤ Z) (hZn : n + 1 ≤ Z) :
    (dampMM n).time ≤ 100 * Z ^ 2 := by
  unfold dampMM
  simp only [time_bind, mulN, addN, time_charge, val_charge, sizeN, size_one]
  have hs0 := size_le_self n
  have hs1 := size_le_self (n + 1)
  have hs4 := size_le_self 4
  have hm1 := size_mul_le n n
  have hm2 := size_mul_le (n + 1) (n + 1)
  have hm3 := size_mul_le (n * n) ((n + 1) * (n + 1))
  have e1 : (n.size + n.size + 1) ^ 2 ≤ (3 * 3) * Z ^ 2 := dqt_sq_le (by omega)
  have e2 : ((n + 1).size + (n + 1).size + 1) ^ 2 ≤ (3 * 3) * Z ^ 2 := dqt_sq_le (by omega)
  have e3 : ((n * n).size + ((n + 1) * (n + 1)).size + 1) ^ 2 ≤ (5 * 5) * Z ^ 2 :=
    dqt_sq_le (by omega)
  have e4 : (Nat.size 4 + (n * n * ((n + 1) * (n + 1))).size + 1) ^ 2 ≤ (7 * 7) * Z ^ 2 :=
    dqt_sq_le (by omega)
  have hZ2 : 2 * Z ≤ Z ^ 2 := by nlinarith
  omega

theorem dampHatXM_bounds (P : DirectedProblem V d) (n : ℕ) (v x0 : V) {Z : ℕ} (hZ : 2 ≤ Z)
    (hZd : d + 2 ≤ Z) (hZn : n + 1 ≤ Z) (hG : gT V d ≤ Z)
    (hE : (engAM (dampInst P n v) (dampInstM P n v).nextM (dampInstM P n v).arrM
      (dampInstM P n v).ersM (dampInstM P n v).wtM (dampInstM P n v).finM (dampInstM P n v).ceU
      (dampInstM P n v).ceX (dampM n) (dampStart P v x0)).time ≤ Z) :
    (dampHatXM P n v x0).time ≤ 200 * Z ^ 2 ∧ sizeQ (dampHatXM P n v x0).val ≤ 6 * Z := by
  have hS := dampStartM_time_le P v x0 hZ hZd hG
  have hM := dampMM_time_le n hZ hZn
  have hEs := sizeQ_engAM_val_le (dampInst P n v) (dampInstM P n v).nextM (dampInstM P n v).arrM
    (dampInstM P n v).ersM (dampInstM P n v).wtM (dampInstM P n v).finM (dampInstM P n v).ceU
    (dampInstM P n v).ceX (dampM n) (dampStart P v x0)
  have hs1 := size_le_self d
  have hs2 := size_le_self (d + 1)
  have hs3 := size_le_self 2
  have hs4 := size_le_self (2 * d)
  have hc : sizeQ (((d + 1 : ℕ) : ℚ) / ((2 * d : ℕ) : ℚ)) ≤ 3 * Z := by
    have := sizeQ_div_le ((d + 1 : ℕ) : ℚ) ((2 * d : ℕ) : ℚ)
    rw [sizeQ_natCast, sizeQ_natCast] at this
    omega
  have hZ2 : 2 * Z ≤ Z ^ 2 := by nlinarith
  constructor
  · rw [dampHatXM_eq]
    simp only [time_bind, dampStartM_val, dampMM_val, addN, castQ, mulN, divQ, mulQ,
      time_charge, val_charge, sizeN, size_one, sizeQ_natCast]
    have e1 : (Nat.size 2 + d.size + 1) ^ 2 ≤ (2 * 2) * Z ^ 2 := dqt_sq_le (by omega)
    have e2 : ((d + 1).size + 1 + ((2 * d).size + 1) + 1) ^ 2 ≤ (4 * 4) * Z ^ 2 :=
      dqt_sq_le (by omega)
    have e3 : (sizeQ (((d + 1 : ℕ) : ℚ) / ((2 * d : ℕ) : ℚ)) +
        sizeQ (engAM (dampInst P n v) (dampInstM P n v).nextM (dampInstM P n v).arrM
          (dampInstM P n v).ersM (dampInstM P n v).wtM (dampInstM P n v).finM
          (dampInstM P n v).ceU (dampInstM P n v).ceX (dampM n) (dampStart P v x0)).val + 1) ^ 2 ≤
        (6 * 6) * Z ^ 2 := dqt_sq_le (by omega)
    omega
  · rw [dampHatXM_eq]
    simp only [val_bind, dampStartM_val, dampMM_val, addN, castQ, mulN, divQ, mulQ, val_charge]
    have := sizeQ_mul_le (((d + 1 : ℕ) : ℚ) / ((2 * d : ℕ) : ℚ))
      (engAM (dampInst P n v) (dampInstM P n v).nextM (dampInstM P n v).arrM
          (dampInstM P n v).ersM (dampInstM P n v).wtM (dampInstM P n v).finM
          (dampInstM P n v).ceU (dampInstM P n v).ceX (dampM n) (dampStart P v x0)).val
    omega

theorem dampRoundUpM_time_le (n : ℕ) (x : ℚ) {Z : ℕ} (hZ : 2 ≤ Z) (hZn : n + 1 ≤ Z)
    (hx : sizeQ x ≤ 6 * Z) : (dampRoundUpM n x).time ≤ 5000 * Z ^ 2 := by
  unfold dampRoundUpM
  simp only [time_bind, addN, castQ, mulQ, addQ, ceilQ, divQ, ltQ, time_charge,
    val_charge, sizeN, time_pure, size_one, sizeQ_one, sizeQ_natCast]
  have s4 : sizeQ (4 : ℚ) = 4 := by decide
  have s32 : sizeQ (3 / 2 : ℚ) ≤ 6 := by
    have h := sizeQ_div_le (3 : ℚ) (2 : ℚ)
    have h3 : sizeQ (3 : ℚ) = 3 := by decide
    have h2 : sizeQ (2 : ℚ) = 3 := by decide
    omega
  have hsn := size_le_self n
  have hsn1 := size_le_self (n + 1)
  have ha : sizeQ (4 * ((n + 1 : ℕ) : ℚ)) ≤ 4 * Z := by
    have h := sizeQ_mul_le (4 : ℚ) ((n + 1 : ℕ) : ℚ)
    rw [sizeQ_natCast] at h
    omega
  have hy : sizeQ (4 * ((n + 1 : ℕ) : ℚ) * x) ≤ 10 * Z := by
    have h := sizeQ_mul_le (4 * ((n + 1 : ℕ) : ℚ)) x
    omega
  have hy' : sizeQ (4 * ((n + 1 : ℕ) : ℚ) * x + 3 / 2) ≤ 27 * Z := by
    have h := sizeQ_add_le (4 * ((n + 1 : ℕ) : ℚ) * x) (3 / 2)
    omega
  have hk : Nat.size ⌈4 * ((n + 1 : ℕ) : ℚ) * x + 3 / 2⌉₊ ≤ 27 * Z + 1 := by
    have h := size_ceil_le (4 * ((n + 1 : ℕ) : ℚ) * x + 3 / 2)
    omega
  have hr : sizeQ ((⌈4 * ((n + 1 : ℕ) : ℚ) * x + 3 / 2⌉₊ : ℚ) / (4 * ((n + 1 : ℕ) : ℚ))) ≤
      31 * Z + 2 := by
    have h := sizeQ_div_le ((⌈4 * ((n + 1 : ℕ) : ℚ) * x + 3 / 2⌉₊ : ℚ)) (4 * ((n + 1 : ℕ) : ℚ))
    rw [sizeQ_natCast] at h
    omega
  have e3 : (sizeQ 4 + ((n + 1).size + 1) + 1) ^ 2 ≤ (4 * 4) * Z ^ 2 := dqt_sq_le (by omega)
  have e4 : (sizeQ (4 * ((n + 1 : ℕ) : ℚ)) + sizeQ x + 1) ^ 2 ≤ (11 * 11) * Z ^ 2 :=
    dqt_sq_le (by omega)
  have e5 : (sizeQ (4 * ((n + 1 : ℕ) : ℚ) * x) + sizeQ (3 / 2 : ℚ) + 1) ^ 2 ≤
      (14 * 14) * Z ^ 2 := dqt_sq_le (by omega)
  have e6 : (sizeQ (4 * ((n + 1 : ℕ) : ℚ) * x + 3 / 2) + 1) ^ 2 ≤ (28 * 28) * Z ^ 2 :=
    dqt_sq_le (by omega)
  have e8 : (Nat.size ⌈4 * ((n + 1 : ℕ) : ℚ) * x + 3 / 2⌉₊ + 1 + sizeQ (4 * ((n + 1 : ℕ) : ℚ)) +
      1) ^ 2 ≤ (33 * 33) * Z ^ 2 := dqt_sq_le (by omega)
  have e9 : (2 + sizeQ ((⌈4 * ((n + 1 : ℕ) : ℚ) * x + 3 / 2⌉₊ : ℚ) / (4 * ((n + 1 : ℕ) : ℚ))) +
      1) ^ 2 ≤ (34 * 34) * Z ^ 2 := dqt_sq_le (by omega)
  have hZ2 : 2 * Z ≤ Z ^ 2 := by nlinarith
  omega

/-- **The core bound** against an abstract scale `Z`. -/
theorem dampQM_time_core (P : DirectedProblem V d) (n : ℕ) (v : V) (vs : List V) {Z : ℕ}
    (hZ : 2 ≤ Z) (hZd : d + 2 ≤ Z) (hZn : n + 1 ≤ Z) (hG : gT V d ≤ Z) (hvs : vs.length ≤ Z)
    (hE : ∀ x0 : V, (engAM (dampInst P n v) (dampInstM P n v).nextM (dampInstM P n v).arrM
      (dampInstM P n v).ersM (dampInstM P n v).wtM (dampInstM P n v).finM (dampInstM P n v).ceU
      (dampInstM P n v).ceX (dampM n) (dampStart P v x0)).time ≤ Z) :
    (dampQM vs P n v).time ≤ 10000 * Z ^ 3 := by
  have hZ2 : 2 * Z ≤ Z ^ 2 := by nlinarith
  have hZ3 : 2 * Z ^ 2 ≤ Z ^ 3 := by nlinarith
  have hX := fun x => dampHatXM_bounds P n v x hZ hZd hZn hG (hE x)
  have hfil : (filterL (fun u => adjGSM P v u) vs).time ≤ vs.length * (3 * gT V d + 1) + 1 :=
    filterL_time_le _ (fun u => (adjGSM_time P v u).le) vs
  have hfil2 : vs.length * (3 * gT V d + 1) ≤ Z * (3 * Z + 1) := Nat.mul_le_mul hvs (by omega)
  have hfil3 : Z * (3 * Z + 1) = 3 * Z ^ 2 + Z := by ring
  have hlen : (filterL (fun u => adjGSM P v u) vs).val.length ≤ vs.length := by
    rw [filterL_val]; exact List.length_filter_le _ _
  have hfold : ∀ (f : ℚ → V → TimeM ℚ) (rest : List V),
      (∀ b a, sizeQ b ≤ 6 * Z → sizeQ (f b a).val ≤ 6 * Z) →
      (∀ b a, sizeQ b ≤ 6 * Z → (f b a).time ≤ 369 * Z ^ 2) → ∀ b, sizeQ b ≤ 6 * Z →
      (foldlL f b rest).time + (dampRoundUpM n (foldlL f b rest).val).time ≤
        rest.length * (369 * Z ^ 2 + 1) + 1 + 5000 * Z ^ 2 := by
    intro f rest h1 h2 b hb
    have := foldlL_time_le_inv f (fun acc : ℚ => sizeQ acc ≤ 6 * Z) h1 h2 b rest hb
    have := dampRoundUpM_time_le n _ hZ hZn
      (foldlL_val_inv f (fun acc : ℚ => sizeQ acc ≤ 6 * Z) h1 b rest hb)
    omega
  unfold dampQM
  simp only [time_bind]
  rcases hN : (filterL (fun u => adjGSM P v u) vs).val with _ | ⟨x0, rest⟩
  · simp only [time_pure]
    omega
  · rw [hN, List.length_cons] at hlen
    simp only [time_bind]
    refine le_trans (Nat.add_le_add hfil (Nat.add_le_add (hX x0).1
      (hfold _ rest ?_ ?_ _ (hX x0).2))) ?_
    · intro b a hb
      simp only [val_bind, ltQ_val, val_pure]
      have key : ∀ c : Bool,
          sizeQ (if c = true then (dampHatXM P n v a).val else b) ≤ 6 * Z := by
        intro c
        cases c
        · simpa using hb
        · simpa using (hX a).2
      exact key _
    · intro b a hb
      simp only [time_bind, ltQ_time, ltQ_val, time_pure]
      have h1 := (hX a).1
      have h2 := (hX a).2
      have e : (sizeQ (dampHatXM P n v a).val + sizeQ b + 1) ^ 2 ≤ (13 * 13) * Z ^ 2 :=
        dqt_sq_le (by omega)
      omega
    · have h4 : rest.length * (369 * Z ^ 2 + 1) ≤ Z * (369 * Z ^ 2 + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h5 : Z * (369 * Z ^ 2 + 1) = 369 * Z ^ 3 + Z := by ring
      omega

end Damp

/-! ## The node -/

variable {d : ℕ}

/-- **Node DM-TIME-OV (v1; replaces `dampQM_time_le_node`).** COMPUTABLE-SIMPLIFIED.md §3 Step 3
("`dampQM_val`, `dampQM_time_le`") and the v0 docstring of the replaced node: "The DAMP mirror runs
in time polynomial in `|vs| + |V| + n` (fixed `d`): `|vs|` adjacency tests, at most `|vs|` engine
runs …, the fold of `min` on rationals of size `≤ (n−1+d+M+size(d+1)+2)^C` (`engA_size_le`) and one
rounding." Given the engine's time bound and output size bound at the DAMP instance (exactly the
clauses of `engAM_time_le` and `engA_size_le` instantiated at `U = DSt V`, `IM = dampInstM P n v`,
`start = dampStart P v x0`, `M = dampM n`, `D = d + 1`, `nE = 1`, `cI = 3·gT V d`, with one
exponent `CA`), the whole DAMP mirror is polynomial.

(Proof note: the size hypothesis `hB` is not needed; the size of the mirror's engine output is
bounded by the engine's time, `sizeQ_engAM_val_le`.) -/
theorem dampQM_time_of_engine_proof (hd : 2 ≤ d) (CA : ℕ)
    (hT : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (v x0 : V),
      (engAM (dampInst P n v) (dampInstM P n v).nextM (dampInstM P n v).arrM
          (dampInstM P n v).ersM (dampInstM P n v).wtM (dampInstM P n v).finM
          (dampInstM P n v).ceU (dampInstM P n v).ceX (dampM n) (dampStart P v x0)).time ≤
        ((dampInst P n v).s + (dampInst P n v).L + dampM n + Fintype.card (DSt V) + 1 +
          (dampStart P v x0).length + Nat.size (d + 1) + 3 * gT V d + (dampInstM P n v).ceU +
          (dampInstM P n v).ceX + 2) ^ CA)
    (hB : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (v x0 : V),
      sizeQ (engA (dampInst P n v) (dampM n) (dampStart P v x0)) ≤
        ((dampInst P n v).s + (dampInst P n v).L + dampM n + Nat.size (d + 1) + 2) ^ CA) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (v : V)
      (vs : List V), (dampQM vs P n v).time ≤ (vs.length + Fintype.card V + n + 2) ^ C := by
  clear hB
  refine ⟨10000 * 20 ^ (3 * (CA + 1)) * (d + 1) ^ (12 * (CA + 1)) + 12 * (CA + 1), ?_⟩
  intro V _ _ P n v vs
  -- the scales (fresh variables, so that `ring`/`omega` do not unfold them)
  obtain ⟨N, hNdef⟩ : ∃ N, N = vs.length + Fintype.card V + n + 2 := ⟨_, rfl⟩
  rw [← hNdef]
  obtain ⟨B, hBdef⟩ : ∃ B, B = vs.length + Fintype.card V + n + d + 2 := ⟨_, rfl⟩
  have hN2 : 2 ≤ N := by omega
  have hB2 : 2 ≤ B := by omega
  have hBN : B ≤ (d + 1) * N := by
    have : d ≤ d * N := Nat.le_mul_of_pos_right d (by omega)
    rw [Nat.add_mul, one_mul]; omega
  have hB4 : B ≤ B ^ 4 := Nat.le_self_pow (by norm_num) B
  have hB4' : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hBB : B ≤ B ^ 2 := Nat.le_self_pow (by norm_num) B
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = (20 * B ^ 4) ^ (CA + 1) := ⟨_, rfl⟩
  have hZ0 : 20 * B ^ 4 ≤ Z := by rw [hZdef]; exact Nat.le_self_pow (by omega) _
  have hZ2 : 2 ≤ Z := by omega
  have hGB : gT V d ≤ B ^ 4 := by
    unfold gT
    calc (Fintype.card V + 1) ^ 2 * (d + 2) ^ 2 ≤ B ^ 2 * B ^ 2 := by
          gcongr <;> omega
      _ = B ^ 4 := by ring
  have hG : gT V d ≤ Z := by omega
  have hE : ∀ x0 : V, (engAM (dampInst P n v) (dampInstM P n v).nextM (dampInstM P n v).arrM
      (dampInstM P n v).ersM (dampInstM P n v).wtM (dampInstM P n v).finM (dampInstM P n v).ceU
      (dampInstM P n v).ceX (dampM n) (dampStart P v x0)).time ≤ Z := by
    intro x0
    refine (hT V P n v x0).trans ?_
    have e1 : (dampInst P n v).s = n - 1 := rfl
    have e2 : (dampInst P n v).L = d := rfl
    have e3 : Fintype.card (DSt V) = Fintype.card V * Fintype.card V + 1 + 1 := by
      rw [Fintype.card_congr (DSt.equivOpt V), Fintype.card_option, Fintype.card_option,
        Fintype.card_prod]
    have e4 : (dampStart P v x0).length ≤ d + 1 := by
      unfold dampStart; rw [List.length_map]; exact nbrList_length_le P v x0
    have e5 : (dampInstM P n v).ceU = 2 * gT V d + 1 := rfl
    have e6 : (dampInstM P n v).ceX = gT V d := rfl
    have e7 := size_le_self (d + 1)
    have e8 : dampM n ≤ 4 * B ^ 4 := by
      unfold dampM
      calc 4 * n ^ 2 * (n + 1) ^ 2 ≤ 4 * B ^ 2 * B ^ 2 := by gcongr <;> omega
        _ = 4 * B ^ 4 := by ring
    have e9 : Fintype.card V * Fintype.card V ≤ B ^ 2 := by
      rw [← pow_two]; exact Nat.pow_le_pow_left (by omega) 2
    have hbase : (dampInst P n v).s + (dampInst P n v).L + dampM n + Fintype.card (DSt V) + 1 +
        (dampStart P v x0).length + Nat.size (d + 1) + 3 * gT V d + (dampInstM P n v).ceU +
        (dampInstM P n v).ceX + 2 ≤ 20 * B ^ 4 := by
      rw [e1, e2, e3, e5, e6]
      omega
    calc _ ≤ (20 * B ^ 4) ^ CA := Nat.pow_le_pow_left hbase CA
      _ ≤ Z := by rw [hZdef]; exact Nat.pow_le_pow_right (by omega) (Nat.le_succ CA)
  have hcore := dampQM_time_core P n v vs hZ2 (by omega) (by omega) hG (by omega) hE
  have hZ3 : Z ^ 3 = 20 ^ (3 * (CA + 1)) * B ^ (12 * (CA + 1)) := by
    rw [hZdef, ← pow_mul, mul_pow, ← pow_mul, Nat.mul_comm (CA + 1) 3,
      show 4 * (3 * (CA + 1)) = 12 * (CA + 1) by ring]
  have hBe : B ^ (12 * (CA + 1)) ≤ (d + 1) ^ (12 * (CA + 1)) * N ^ (12 * (CA + 1)) := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hBN _
  have hK := dqt_le_pow hN2 (10000 * 20 ^ (3 * (CA + 1)) * (d + 1) ^ (12 * (CA + 1)))
  calc (dampQM vs P n v).time ≤ 10000 * Z ^ 3 := hcore
    _ = 10000 * 20 ^ (3 * (CA + 1)) * B ^ (12 * (CA + 1)) := by
        rw [hZ3, Nat.mul_assoc]
    _ ≤ 10000 * 20 ^ (3 * (CA + 1)) * ((d + 1) ^ (12 * (CA + 1)) * N ^ (12 * (CA + 1))) :=
        Nat.mul_le_mul_left _ hBe
    _ = (10000 * 20 ^ (3 * (CA + 1)) * (d + 1) ^ (12 * (CA + 1))) * N ^ (12 * (CA + 1)) := by
        simp only [Nat.mul_assoc]
    _ ≤ N ^ (10000 * 20 ^ (3 * (CA + 1)) * (d + 1) ^ (12 * (CA + 1))) * N ^ (12 * (CA + 1)) :=
        Nat.mul_le_mul_right _ hK
    _ = N ^ (10000 * 20 ^ (3 * (CA + 1)) * (d + 1) ^ (12 * (CA + 1)) + 12 * (CA + 1)) := by
        rw [← pow_add]

/-- **Node DM-TIME-OV** in the form of its statement proposition. -/
theorem dampQM_time_of_engine : P_dampQM_time_of_engine :=
  fun hd CA hT hB => dampQM_time_of_engine_proof hd CA hT hB

end CritFPTAS.DampQ.N
