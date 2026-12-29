import CritFPTAS.MSATabMirror
import CritFPTAS.KEnum2N_darts
import CritFPTAS.klakitDefsEnum

/-!
# MS-A TABLE-CONSTRUCT node `tabLawM_time` (`MSATabNodes.lean:162`): refutation and bounded proofs

The frozen statement `tabLawM_time` (`MSATabNodes.lean:162-167`) quantifies over unbounded `i : ℕ`
with an `i`-independent RHS, which is false for every `d ≥ 1` and every `tp : TabParams` because
`tabLawM` (`MSATabMirror.lean:391`) executes `ltN i 12` at cost `sizeN i + sizeN 12 + 1`. We prove:
* `tabLawM_time_refute`: formal refutation of the frozen statement for every `1 ≤ d` and `tp`.
* `tabLawM_time_add_sizeN`: for all `i : ℕ`, time `≤ (|V|+n+sizeQ q+2)^C · (d+2)^(C·kOf) + 7·sizeN i`.
* `tabLawM_time_bounded`: the frozen RHS holds for all `i < 27 + 12 * nL d`.
* `tabLawM_time_fin`: the frozen RHS holds for all `i : Fin (tabQ tp V P Dp n q t).tab.k`
  (matching `tabLawM_val` and `CITNM.LawHonest`).
-/

/- Fixed-run specialization. The bound is uniform in P. Its graph primitive times use gT.
   MSARun supplies storedProblem with materialized rows. graphM and rootSlotsM are paid by
   the outer mirrors, so no edge-list scan belongs in this exponent. -/
set_option linter.unusedSectionVars false

namespace CritFPTAS.MSATab

open Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost
open CritFPTAS.EngA (gT slotM memSM adjGM slotM_val slotM_time memSM_val memSM_time adjGM_val adjGM_time)
open CritFPTAS.MSA (TabParams)

/-! ## 1. Refutation of the frozen statement (`MSATabNodes.lean:162-167`) -/

/-- Formal refutation of frozen `tabLawM_time` (`MSATabNodes.lean:162-167`) for all `1 ≤ d`. -/
theorem tabLawM_time_refute {d : ℕ} (hd : 1 ≤ d) (tp : TabParams) :
    ¬ (∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (q : ℚ)
      (i : ℕ) (p : Option V) (c : V) (ℓ : Letter d) (T : List V),
      (tabLawM tp P n q i p c ℓ T).time ≤
        (Fintype.card V + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * kOf tp n q)) := by
  rintro ⟨C, hC⟩
  let P : DirectedProblem Unit d :=
    { G := ⊥
      decAdj := inferInstance
      S := {()}
      root := ()
      root_mem := Finset.mem_singleton_self ()
      slots := fun _ _ _ => none
      slot_adj := fun _ _ _ _ h => by cases h
      slot_inj := fun _ _ _ _ _ h => by cases h
      slot_cover := fun _ _ _ _ hadj => by cases hadj }
  let ℓ : Letter d := (Equiv.refl (Fin d), ⟨0, hd⟩)
  let M : ℕ := (Fintype.card Unit + 0 + sizeQ (1 : ℚ) + 2) ^ C * (d + 2) ^ (C * kOf tp 0 1)
  have h := hC Unit P 0 1 (2 ^ M) none () ℓ []
  have hlt : (ltN (2 ^ M) 12).time ≤ (tabLawM tp P 0 1 (2 ^ M) none () ℓ []).time := by
    simp only [tabLawM, time_bind]
    omega
  have hsz : M < (ltN (2 ^ M) 12).time := by
    simp only [ltN_time, sizeN]
    have hpow : M < Nat.size (2 ^ M) := Nat.lt_size.mpr le_rfl
    omega
  omega

/-! ## 2. Combinator and arithmetic helpers -/

section Helpers

private theorem findL_time_le_mem {α : Type} (p : α → TimeM Bool) {c : ℕ} :
    ∀ l : List α, (∀ a ∈ l, (p a).time ≤ c) → (findL p l).time ≤ l.length * (c + 1) + 1
  | [], _ => by simp [findL]
  | a :: l, hc => by
    simp only [findL, time_bind, List.length_cons]
    have h1 := hc a List.mem_cons_self
    have h2 := findL_time_le_mem p l (fun b hb => hc b (List.mem_cons_of_mem a hb))
    split
    · simp only [time_charge]; rw [Nat.succ_mul]; omega
    · simp only [time_bind, time_charge]; rw [Nat.succ_mul]; omega

private theorem findL_val_mem {α : Type} (p : α → TimeM Bool) :
    ∀ (l : List α) {a : α}, (findL p l).val = some a → a ∈ l
  | [], _, h => by simp [findL] at h
  | x :: l, a, h => by
    simp only [findL, val_bind] at h
    cases hc : (p x).val
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, val_bind, val_charge] at h
      exact List.mem_cons_of_mem x (findL_val_mem p l h)
    · simp only [hc, ↓reduceIte, val_charge, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self

private theorem flatMapL_time_le_mem {α β : Type} (f : α → TimeM (List β)) {c : ℕ} (l : List α)
    (hc : ∀ a ∈ l, (f a).time ≤ c) : (flatMapL f l).time ≤ l.length * (c + 1) + 1 := by
  rw [flatMapL_time]
  have := hc_sum_map_le_mul l (fun a => (f a).time) hc
  rw [Nat.mul_succ]; omega

private theorem abs_rat_le_num_natAbs (x : ℚ) : |x| ≤ (x.num.natAbs : ℚ) := by
  have hden : (1 : ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  have h := Rat.mul_den_eq_num x
  have h1 : |x| * (x.den : ℚ) = (x.num.natAbs : ℚ) := by
    rw [← abs_of_pos (show (0 : ℚ) < x.den by exact_mod_cast x.den_pos), ← abs_mul, h,
      Nat.cast_natAbs, Int.cast_abs]
  nlinarith [abs_nonneg x]

private theorem pow_add_le {Z a b x y : ℕ} (hZ : 2 ≤ Z) (hx : x ≤ Z ^ a) (hy : y ≤ Z ^ b) :
    x + y ≤ Z ^ (max a b + 1) := by
  have h1 : x ≤ Z ^ max a b := hx.trans (Nat.pow_le_pow_right (by omega) (le_max_left a b))
  have h2 : y ≤ Z ^ max a b := hy.trans (Nat.pow_le_pow_right (by omega) (le_max_right a b))
  calc x + y ≤ 2 * Z ^ max a b := by omega
    _ ≤ Z * Z ^ max a b := Nat.mul_le_mul_right _ hZ
    _ = Z ^ (max a b + 1) := by rw [pow_succ']

private theorem mul_pow_le {P k c e : ℕ} (hP : 2 ≤ P) (hc : c ≤ 2 ^ k) :
    c * P ^ e ≤ P ^ (e + k) := by
  have hck : c ≤ P ^ k := hc.trans (Nat.pow_le_pow_left hP k)
  calc c * P ^ e ≤ P ^ k * P ^ e := Nat.mul_le_mul_right _ hck
    _ = P ^ (e + k) := by rw [← pow_add, add_comm]

end Helpers

/-! ## 3. Elementary time and length bounds for TABLE-M primitives (`MSATabMirror.lean`) -/

section Elem

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

private theorem listEqM_time_le (d : ℕ) :
    ∀ (a T : List V), (listEqM d a T).time ≤ a.length * (gT V d + 2)
  | [], T => by cases T <;> simp [listEqM]
  | x :: xs, [] => by simp [listEqM]
  | x :: xs, y :: ys => by
    simp only [listEqM, time_bind, time_pure, add_zero, List.length_cons]
    have h1 : (anyL (eqC (gT V d) x) [y]).time = gT V d + 2 := by simp [anyL, eqC]
    have h2 := listEqM_time_le d xs ys
    rw [h1, Nat.succ_mul]; omega

private theorem nilLawM_time (d : ℕ) (T : List V) : (nilLawM d T).time = 0 := by
  unfold nilLawM
  cases T <;> simp [listEqM]

private theorem revPortM_bounds (P : DirectedProblem V d) (p : Option V) (x : V) :
    (revPortM P p x).time ≤ 3 * gT V d ∧ (revPortM P p x).val.length ≤ 1 := by
  cases p with
  | none => simp [revPortM]
  | some y =>
    simp only [revPortM, time_bind, val_bind, memSM_time, adjGM_time]
    split_ifs <;> simp <;> omega

private theorem slotPortsM_bounds (P : DirectedProblem V d) (p : Option V) (x : V) :
    (slotPortsM P p x).time ≤ (2 * d + 1) * gT V d + 2 * d + 2 ∧
      (slotPortsM P p x).val.length ≤ d := by
  unfold slotPortsM
  simp only [time_bind, val_bind, memSM_time]
  split_ifs
  · constructor
    · simp only [time_bind, mapL_val, val_pure, List.map_id']
      have h1 : (mapL (fun j : Fin d => (pure j : TimeM (Fin d))) (List.finRange d)).time =
          d + 1 := by rw [mapL_time]; simp
      have h2 : (flatMapL (fun j => do
          let o ← slotM P x p j
          match o with
          | none => pure []
          | some u => do
            let b ← memSM P u
            if b then pure [u] else pure []) (List.finRange d)).time ≤
          d * (2 * gT V d + 1) + 1 := by
        refine (flatMapL_time_le _ (c := 2 * gT V d) (fun j => ?_) _).trans (by simp)
        simp only [time_bind, slotM_time, slotM_val]
        cases P.slots x p j with
        | none => simp; omega
        | some u => simp only [time_bind, memSM_time]; split_ifs <;> simp <;> omega
      have hmul : d * (2 * gT V d + 1) + gT V d = (2 * d + 1) * gT V d + d := by ring
      rw [h1]
      exact (Nat.add_le_add_left (Nat.add_le_add_left h2 (d + 1)) (gT V d)).trans (by omega)
    · simp only [val_bind, mapL_val, val_pure, List.map_id', flatMapL_val, List.length_flatMap]
      refine (hc_sum_map_le_mul _ _ (c := 1) fun j _ => ?_).trans (by simp)
      simp only [slotM_val]
      cases P.slots x p j with
      | none => simp
      | some u => simp only [val_bind]; split_ifs <;> simp
  · have : gT V d ≤ (2 * d + 1) * gT V d := Nat.le_mul_of_pos_left _ (by omega)
    simp; omega

private theorem portsCM_bounds (P : DirectedProblem V d) (p : Option V) (x : V) :
    (portsCM P p x).time ≤ (2 * d + 4) * gT V d + 2 * d + 2 ∧
      (portsCM P p x).val.length ≤ d + 1 := by
  obtain ⟨hr1, hr2⟩ := revPortM_bounds P p x
  obtain ⟨hs1, hs2⟩ := slotPortsM_bounds P p x
  have hmul : 3 * gT V d + (2 * d + 1) * gT V d = (2 * d + 4) * gT V d := by ring
  unfold portsCM
  simp only [time_bind, val_bind]
  cases (revPortM P p x).val with
  | nil => simp; omega
  | cons y ys => simp; omega

private theorem portAtM_time_le (P : DirectedProblem V d) (q : Option V) (x : V) (j : ℕ) :
    (portAtM P q x j).time ≤ (2 * d + 4) * gT V d + 3 * d + j + 5 := by
  obtain ⟨hp1, hp2⟩ := portsCM_bounds P q x
  unfold portAtM
  simp only [time_bind, getL, time_charge]
  have hm : (mapL (fun y => (pure (some y) : TimeM (Option V))) (portsCM P q x).val).time =
      (portsCM P q x).val.length + 1 := by rw [mapL_time]; simp
  rw [hm]; omega

private theorem decodeFromCM_bounds (P : DirectedProblem V d) (u : V) (p₀ : Option V) :
    ∀ (σ : List (Fin (d + 2))) (q : Option V) (x : V),
      (decodeFromCM P u p₀ q x σ).time ≤ σ.length * ((2 * d + 4) * gT V d + 7 * d + 11) ∧
        (decodeFromCM P u p₀ q x σ).val.length ≤ σ.length
  | [], _, _ => by simp [decodeFromCM]
  | j :: σ, q, x => by
    have hj : j.val ≤ d + 1 := by omega
    have hadd : (addN d 1).time ≤ d + 2 := by
      simp only [addN, time_charge, sizeN, size_one]; have := size_le_self d; omega
    have heq : (eqN j.val (d + 1)).time ≤ 2 * d + 3 := by
      simp only [eqN_time, sizeN]
      have := size_le_self j.val; have := size_le_self (d + 1); omega
    have hport : (portAtM P q x j.val).time ≤ (2 * d + 4) * gT V d + 4 * d + 6 :=
      (portAtM_time_le P q x j.val).trans (by omega)
    have hadd_v : (addN d 1).val = d + 1 := rfl
    unfold decodeFromCM
    simp only [time_bind, val_bind, hadd_v, List.length_cons]
    split_ifs
    · obtain ⟨ht, hl⟩ := decodeFromCM_bounds P u p₀ σ p₀ u
      rw [Nat.succ_mul]; constructor <;> omega
    · simp only [time_bind, val_bind]
      cases (portAtM P q x j.val).val with
      | none =>
        dsimp only
        obtain ⟨ht, hl⟩ := decodeFromCM_bounds P u p₀ σ q x
        rw [Nat.succ_mul]; constructor <;> omega
      | some y =>
        obtain ⟨ht, hl⟩ := decodeFromCM_bounds P u p₀ σ (some x) y
        simp only [time_bind, val_bind, time_pure, val_pure, add_zero, List.length_cons]
        rw [Nat.succ_mul]; constructor <;> omega

private theorem reqAddrM_bounds (P : DirectedProblem V d) (p : Option V) (c : V) (q : ℕ)
    (σ : List (Fin (d + 2))) :
    (reqAddrM P p c q σ).time ≤ q + 1 + σ.length * ((2 * d + 4) * gT V d + 7 * d + 11) ∧
      (reqAddrM P p c q σ).val.length ≤ σ.length + 1 := by
  obtain ⟨ht, hl⟩ := decodeFromCM_bounds P c p σ p c
  unfold reqAddrM
  simp only [time_bind, val_bind, eqN_time, sizeN, Nat.size_zero]
  have hsq := size_le_self q
  split_ifs
  · simp; omega
  · simp only [decodeCM, time_bind, val_bind, time_pure, val_pure, add_zero, List.length_cons]
    constructor <;> omega

private theorem strLM_bounds (d : ℕ) :
    ∀ q : ℕ, (strLM d q).val.length = (d + 2) ^ q ∧
      (∀ σ ∈ (strLM d q).val, σ.length = q) ∧
      (strLM d q).time ≤ 5 * q * (d + 2) ^ q
  | 0 => by simp [strLM]
  | q + 1 => by
    obtain ⟨hlen, hmem, ht⟩ := strLM_bounds d q
    have hmap : (mapL (fun a : Fin (d + 2) => (pure a : TimeM (Fin (d + 2))))
        (List.finRange (d + 2))).time = d + 3 := by rw [mapL_time]; simp
    have hmap_val : (mapL (fun a : Fin (d + 2) => (pure a : TimeM (Fin (d + 2))))
        (List.finRange (d + 2))).val = List.finRange (d + 2) := by simp
    refine ⟨?_, ?_, ?_⟩
    · simp only [strLM, val_bind, hmap_val, flatMapL_val, mapL_val, val_pure, List.length_flatMap,
        List.length_map, hlen, List.map_const', List.sum_replicate, List.length_finRange,
        smul_eq_mul, pow_succ']
    · intro σ hσ
      simp only [strLM, val_bind, hmap_val, flatMapL_val, mapL_val, val_pure, List.mem_flatMap,
        List.mem_map] at hσ
      obtain ⟨_, _, τ, hτ, rfl⟩ := hσ
      simp [hmem τ hτ]
    · simp only [strLM, time_bind, hmap, hmap_val]
      have hfm : (flatMapL (fun a => mapL (fun σ => pure (a :: σ)) (strLM d q).val)
          (List.finRange (d + 2))).time ≤ (d + 2) * ((d + 2) ^ q + 2) + 1 := by
        refine (flatMapL_time_le _ (c := (d + 2) ^ q + 1) (fun a => ?_) _).trans (by simp)
        rw [mapL_time]; simp [hlen]
      have hpow : d + 2 ≤ (d + 2) ^ (q + 1) := by
        calc d + 2 = (d + 2) ^ 1 := (pow_one _).symm
          _ ≤ (d + 2) ^ (q + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow2 : (d + 2) ^ q ≤ (d + 2) ^ (q + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ q)
      have h2 : 2 ≤ (d + 2) ^ (q + 1) := le_trans (by omega) hpow
      have hmul : (d + 2) * (d + 2) ^ q = (d + 2) ^ (q + 1) := by rw [pow_succ']
      have hqmul : 5 * q * (d + 2) ^ q ≤ 5 * q * (d + 2) ^ (q + 1) :=
        Nat.mul_le_mul_left _ hpow2
      nlinarith

private theorem lensM_bounds (H : ℕ) :
    (lensM H).val.length = H ∧ (∀ b ∈ (lensM H).val, 1 ≤ b ∧ b ≤ H) ∧
      (lensM H).time ≤ H * (H + 3) + 1 := by
  refine ⟨by simp [lensM], ?_, ?_⟩
  · intro b hb
    simp only [lensM, addN, mapL_val, val_charge, List.mem_map, List.mem_finRange, true_and] at hb
    obtain ⟨j, rfl⟩ := hb
    omega
  · unfold lensM
    refine (hc_mapL_time_le _ (c := H + 2) (fun j => ?_) _).trans (by simp)
    simp only [addN, time_charge, sizeN, size_one]
    have := size_le_self j.val; omega

private theorem pathStepM_bounds (P : DirectedProblem V d) (b : ℕ)
    (L : List (List V × (Option V × V))) (hlen : ∀ e ∈ L, e.1.length = b + 1) :
    (pathStepM P L).val.length ≤ L.length * (d + 1) ∧
      (∀ e ∈ (pathStepM P L).val, e.1.length = b + 2) ∧
      (pathStepM P L).time ≤
        L.length * ((2 * d + 4) * gT V d + 2 * d + 4 +
          (d + 1) * ((b + 1) * (gT V d + 1) + 2)) + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [pathStepM, flatMapL_val, List.length_flatMap]
    refine hc_sum_map_le_mul _ _ fun e _ => ?_
    simp only [val_bind, flatMapL_val, List.length_flatMap]
    refine (hc_sum_map_le_mul _ _ (c := 1) fun y _ => by split_ifs <;> simp).trans ?_
    have := (portsCM_bounds P e.2.1 e.2.2).2; omega
  · intro e he
    simp only [pathStepM, flatMapL_val, val_bind, List.mem_flatMap] at he
    obtain ⟨e', he', y, _, hy⟩ := he
    split_ifs at hy
    · simp at hy
    · simp only [val_pure, List.mem_singleton] at hy
      subst hy; simp [hlen e' he']
  · unfold pathStepM
    refine (flatMapL_time_le_mem _ L
      (c := (2 * d + 4) * gT V d + 2 * d + 3 + (d + 1) * ((b + 1) * (gT V d + 1) + 2))
      fun e he => ?_).trans ?_
    · simp only [time_bind]
      obtain ⟨hp1, hp2⟩ := portsCM_bounds P e.2.1 e.2.2
      have hfm : (flatMapL (fun y => do
          let b ← anyL (eqC (gT V d) y) e.1
          if b then pure [] else pure [(y :: e.1, (some e.2.2, y))])
          (portsCM P e.2.1 e.2.2).val).time ≤
          (d + 1) * ((b + 1) * (gT V d + 1) + 2) + 1 := by
        refine (flatMapL_time_le _ (c := (b + 1) * (gT V d + 1) + 1) (fun y => ?_) _).trans ?_
        · simp only [time_bind]
          have ha := anyL_time_le (eqC (gT V d) y) (c := gT V d) (fun _ => le_rfl) e.1
          rw [hlen e he] at ha
          split_ifs <;> simp <;> omega
        · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hp2) 1
      omega
    · have e : (2 * d + 4) * gT V d + 2 * d + 3 + (d + 1) * ((b + 1) * (gT V d + 1) + 2) + 1 =
          (2 * d + 4) * gT V d + 2 * d + 4 + (d + 1) * ((b + 1) * (gT V d + 1) + 2) := by ring
      rw [e]

private theorem pathsIterM_bounds (P : DirectedProblem V d) (p : Option V) (u : V) :
    ∀ b : ℕ, (pathsIterM P p u b).val.length ≤ (d + 1) ^ b ∧
      (∀ e ∈ (pathsIterM P p u b).val, e.1.length = b + 1) ∧
      (pathsIterM P p u b).time ≤
        b * (d + 1) ^ b *
          ((2 * d + 4) * gT V d + 2 * d + 5 + (d + 1) * ((b + 1) * (gT V d + 1) + 2))
  | 0 => by simp [pathsIterM]
  | b + 1 => by
    obtain ⟨hl, hm, ht⟩ := pathsIterM_bounds P p u b
    obtain ⟨hs1, hs2, hs3⟩ := pathStepM_bounds P b (pathsIterM P p u b).val hm
    refine ⟨?_, ?_, ?_⟩
    · simp only [pathsIterM, val_bind]
      exact hs1.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ hl)
    · simpa only [pathsIterM, val_bind] using hs2
    · simp only [pathsIterM, time_bind]
      set C0 := (2 * d + 4) * gT V d + 2 * d + 5 + (d + 1) * ((b + 1) * (gT V d + 1) + 2)
      set C1 := (2 * d + 4) * gT V d + 2 * d + 5 + (d + 1) * ((b + 1 + 1) * (gT V d + 1) + 2)
      have hC : C0 ≤ C1 := by dsimp [C0, C1]; gcongr; omega
      have hp1 : 1 ≤ (d + 1) ^ b := Nat.one_le_pow b (d + 1) (by omega)
      have hpow : (d + 1) ^ b ≤ (d + 1) ^ (b + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ b)
      have hstep : (pathStepM P (pathsIterM P p u b).val).time ≤ (d + 1) ^ b * C0 := by
        have h3 : (pathsIterM P p u b).val.length * (C0 - 1) + 1 ≤ (d + 1) ^ b * (C0 - 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1
        have hC0 : 1 ≤ C0 := by dsimp [C0]; omega
        calc (pathStepM P (pathsIterM P p u b).val).time
            ≤ (pathsIterM P p u b).val.length * (C0 - 1) + 1 := by
              simpa [C0] using hs3
          _ ≤ (d + 1) ^ b * (C0 - 1) + 1 := h3
          _ ≤ (d + 1) ^ b * (C0 - 1) + (d + 1) ^ b := by omega
          _ = (d + 1) ^ b * C0 := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hC0]
      have hsum : (pathsIterM P p u b).time + (pathStepM P (pathsIterM P p u b).val).time ≤
          (b + 1) * (d + 1) ^ b * C0 := by
        calc _ ≤ b * (d + 1) ^ b * C0 + (d + 1) ^ b * C0 := Nat.add_le_add ht hstep
          _ = (b + 1) * (d + 1) ^ b * C0 := by ring
      exact hsum.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) hC)

private theorem revLM_bounds (l : List V) :
    (revLM l).val.length = l.length ∧ (revLM l).time ≤ l.length + 1 := by
  have hlen : ∀ (acc : List V) (xs : List V),
      (foldlL (fun a x => (pure (x :: a) : TimeM (List V))) acc xs).val.length =
        acc.length + xs.length := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp [foldlL]
    | cons x xs ih =>
      simp only [foldlL, val_bind, val_pure, val_charge, ih, List.length_cons]; omega
  refine ⟨by simpa [revLM] using hlen [] l, ?_⟩
  simpa [revLM] using foldlL_time_le (fun (acc : List V) a => (pure (a :: acc) : TimeM (List V)))
    (c := 0) (fun _ _ => le_rfl) [] l

private theorem simplePathsCM_bounds (P : DirectedProblem V d) (p : Option V) (u : V) (b : ℕ) :
    (simplePathsCM P p u b).val.length ≤ (d + 1) ^ b ∧
      (∀ L ∈ (simplePathsCM P p u b).val, L.length = b + 1) ∧
      (simplePathsCM P p u b).time ≤
        b * (d + 1) ^ b *
          ((2 * d + 4) * gT V d + 2 * d + 5 + (d + 1) * ((b + 1) * (gT V d + 1) + 2)) +
        (d + 1) ^ b * (b + 3) + 1 := by
  obtain ⟨hl, hm, ht⟩ := pathsIterM_bounds P p u b
  refine ⟨by simp [simplePathsCM, hl], ?_, ?_⟩
  · intro L hL
    simp only [simplePathsCM, val_bind, mapL_val, List.mem_map] at hL
    obtain ⟨e, he, rfl⟩ := hL
    rw [(revLM_bounds e.1).1, hm e he]
  · simp only [simplePathsCM, time_bind]
    have hmap : (mapL (fun e : List V × (Option V × V) => revLM e.1)
        (pathsIterM P p u b).val).time ≤ (d + 1) ^ b * (b + 3) + 1 := by
      refine (mapL_time_le_mem _ _ (c := b + 2) fun e he => ?_).trans ?_
      · have := (revLM_bounds e.1).2; rw [hm e he] at this; exact this
      · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1
    omega

private theorem dartRevM_bounds (P : DirectedProblem V d) (x : Option V × V) :
    (dartRevM P x).time ≤ 2 * gT V d ∧ (dartRevM P x).val.length ≤ 1 := by
  unfold dartRevM
  cases x.1 with
  | none => simp
  | some y => simp only [time_bind, val_bind, memSM_time, adjGM_time]; split_ifs <;> simp <;> omega

private theorem ballStepM_bounds (P : DirectedProblem V d) (L : List (Option V × V)) :
    (ballStepM P L).val.length ≤ L.length * (d + 2) ∧
      (ballStepM P L).time ≤
        (L.length * (d + 2) + 1) ^ 2 * ((2 * d + 5) * gT V d + d + 10) + (gT V d + 3) ^ 2 := by
  have hM_time : (flatMapL (fun x => do
      let s ← KEnum2.dartSuccM P x
      let r ← dartRevM P x
      flatMapL (fun l => pure l) [[x], s, r]) L).time ≤
      L.length * (d * (2 * gT V d + 1) + 2 * gT V d + 6) + 1 := by
    refine flatMapL_time_le _ (c := d * (2 * gT V d + 1) + 2 * gT V d + 5) (fun x => ?_) L
    simp only [time_bind]
    have h1 := KEnum2.N.dartSuccM_time_le P x
    have h2 := (dartRevM_bounds P x).1
    have h3 : (flatMapL (fun l : List (Option V × V) => (pure l : TimeM (List (Option V × V))))
        [[x], (KEnum2.dartSuccM P x).val, (dartRevM P x).val]).time = 4 := by
      rw [flatMapL_time]; simp
    omega
  have hM_len : (flatMapL (fun x => do
      let s ← KEnum2.dartSuccM P x
      let r ← dartRevM P x
      flatMapL (fun l => pure l) [[x], s, r]) L).val.length ≤ L.length * (d + 2) := by
    simp only [flatMapL_val, val_bind, val_pure, List.length_flatMap, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, List.length_singleton]
    refine hc_sum_map_le_mul _ _ fun x _ => ?_
    have h1 : (KEnum2.dartSuccM P x).val.length ≤ d := by
      rw [KEnum2.dartSuccM_val]; exact KEnum.N.dartsQM_time_le_lenSucc P x
    have h2 := (dartRevM_bounds P x).2
    omega
  refine ⟨?_, ?_⟩
  · simp only [ballStepM, val_bind, dedupL_val]
    exact (List.dedup_sublist _).length_le.trans hM_len
  · unfold ballStepM
    simp only [time_bind, mulN, addN, time_charge, val_charge]
    have hg2 : (sizeN 2 + sizeN (gT V d) + 1) ^ 2 ≤ (gT V d + 3) ^ 2 := by
      refine Nat.pow_le_pow_left ?_ 2
      have h2 : sizeN 2 = 2 := by decide
      have := size_le_self (gT V d); simp only [sizeN] at *; omega
    have hce : sizeN (2 * gT V d) + sizeN 1 + 1 ≤ 2 * gT V d + 2 := by
      have := size_le_self (2 * gT V d); simp only [sizeN, size_one] at *; omega
    have hdd := dedupL_time_le (2 * gT V d + 1)
      (flatMapL (fun x => do
        let s ← KEnum2.dartSuccM P x
        let r ← dartRevM P x
        flatMapL (fun l => pure l) [[x], s, r]) L).val
    have hdd' : ((flatMapL (fun x => do
        let s ← KEnum2.dartSuccM P x
        let r ← dartRevM P x
        flatMapL (fun l => pure l) [[x], s, r]) L).val.length + 1) ^ 2 * (2 * gT V d + 1 + 2) ≤
        (L.length * (d + 2) + 1) ^ 2 * (2 * gT V d + 3) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have hsq : L.length + 1 ≤ (L.length * (d + 2) + 1) ^ 2 := by
      have h1 : L.length + 1 ≤ L.length * (d + 2) + 1 := by nlinarith only
      nlinarith only [h1]
    have hlin : L.length * (d * (2 * gT V d + 1) + 2 * gT V d + 6) + 1 + (2 * gT V d + 2) ≤
        (L.length * (d + 2) + 1) ^ 2 * ((2 * d + 3) * gT V d + d + 7) := by
      have e1 : d * (2 * gT V d + 1) + 2 * gT V d + 6 = (2 * d + 2) * gT V d + d + 6 := by ring
      rw [e1]
      have h2 : L.length * ((2 * d + 2) * gT V d + d + 6) + 1 + (2 * gT V d + 2) ≤
          (L.length + 1) * ((2 * d + 3) * gT V d + d + 7) := by nlinarith only
      exact h2.trans (Nat.mul_le_mul_right _ hsq)
    have e2 : (L.length * (d + 2) + 1) ^ 2 * ((2 * d + 3) * gT V d + d + 7) +
        (L.length * (d + 2) + 1) ^ 2 * (2 * gT V d + 3) =
        (L.length * (d + 2) + 1) ^ 2 * ((2 * d + 5) * gT V d + d + 10) := by ring
    omega

private theorem ballIterM_bounds (P : DirectedProblem V d) :
    ∀ (r : ℕ) (L : List (Option V × V)),
      (ballIterM P r L).val.length ≤ L.length * (d + 2) ^ r ∧
      (ballIterM P r L).time ≤
        r * ((L.length * (d + 2) ^ r + 1) ^ 2 * ((2 * d + 5) * gT V d + d + 10) +
          (gT V d + 3) ^ 2)
  | 0, L => by simp [ballIterM]
  | r + 1, L => by
    obtain ⟨hs1, hs2⟩ := ballStepM_bounds P L
    obtain ⟨hr1, hr2⟩ := ballIterM_bounds P r (ballStepM P L).val
    have hlen : (ballStepM P L).val.length * (d + 2) ^ r ≤ L.length * (d + 2) ^ (r + 1) := by
      calc (ballStepM P L).val.length * (d + 2) ^ r
          ≤ L.length * (d + 2) * (d + 2) ^ r := Nat.mul_le_mul_right _ hs1
        _ = L.length * (d + 2) ^ (r + 1) := by rw [pow_succ']; ring
    have hlen0 : L.length * (d + 2) ≤ L.length * (d + 2) ^ (r + 1) :=
      Nat.mul_le_mul_left _ (by
        calc d + 2 = (d + 2) ^ 1 := (pow_one _).symm
          _ ≤ (d + 2) ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega))
    refine ⟨?_, ?_⟩
    · simp only [ballIterM, val_bind]; exact hr1.trans hlen
    · simp only [ballIterM, time_bind]
      set W := (L.length * (d + 2) ^ (r + 1) + 1) ^ 2 * ((2 * d + 5) * gT V d + d + 10) +
        (gT V d + 3) ^ 2
      have h1 : (ballStepM P L).time ≤ W := by
        refine hs2.trans ?_; dsimp [W]; gcongr
      have h2 : (ballIterM P r (ballStepM P L).val).time ≤ r * W := by
        refine hr2.trans ?_; dsimp [W]; gcongr
      calc _ ≤ W + r * W := Nat.add_le_add h1 h2
        _ = (r + 1) * W := by ring

private theorem ballLawM_time_le (P : DirectedProblem V d) (r : ℕ) (p : Option V) (c : V)
    (T : List V) :
    (ballLawM P r p c T).time ≤
      gT V d +
      r * (((d + 2) ^ r + 1) ^ 2 * ((2 * d + 5) * gT V d + d + 10) + (gT V d + 3) ^ 2) +
      ((d + 2) ^ r + 1) + ((d + 2) ^ r + 1) ^ 2 * (gT V d + 2) +
      (d + 2) ^ r * (gT V d + 2) := by
  have h1le : 1 ≤ (d + 2) ^ r := Nat.one_le_pow r (d + 2) (by omega)
  have hball : (ballLM P r p c).val.length ≤ (d + 2) ^ r ∧
      (ballLM P r p c).time ≤
        gT V d +
        r * (((d + 2) ^ r + 1) ^ 2 * ((2 * d + 5) * gT V d + d + 10) + (gT V d + 3) ^ 2) +
        ((d + 2) ^ r + 1) + ((d + 2) ^ r + 1) ^ 2 * (gT V d + 2) := by
    unfold ballLM
    simp only [time_bind, val_bind, memSM_time]
    split_ifs
    · obtain ⟨hl, ht⟩ := ballIterM_bounds P r [(p, c)]
      simp only [List.length_singleton, one_mul] at hl ht
      have hmap : (mapL (fun x : Option V × V => (pure x.2 : TimeM V))
          (ballIterM P r [(p, c)]).val).time = (ballIterM P r [(p, c)]).val.length + 1 := by
        rw [mapL_time]; simp
      have hdd := dedupL_time_le (gT V d) (List.map (fun a : Option V × V => a.2)
          (ballIterM P r [(p, c)]).val)
      rw [List.length_map] at hdd
      have hdd' : ((ballIterM P r [(p, c)]).val.length + 1) ^ 2 * (gT V d + 2) ≤
          ((d + 2) ^ r + 1) ^ 2 * (gT V d + 2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
      refine ⟨?_, ?_⟩
      · simp only [val_bind, mapL_val, val_pure, dedupL_val]
        exact (List.dedup_sublist _).length_le.trans (by simpa using hl)
      · simp only [time_bind, hmap, mapL_val, val_pure]
        omega
    · simp; omega
  unfold ballLawM
  simp only [time_bind]
  have heq := listEqM_time_le d (ballLM P r p c).val T
  have heq' : (ballLM P r p c).val.length * (gT V d + 2) ≤ (d + 2) ^ r * (gT V d + 2) :=
    Nat.mul_le_mul_right _ hball.1
  split_ifs <;> simp <;> omega

private theorem targetM_time_le (P : DirectedProblem V d) (p : Option V) (c : V) (ℓ : Letter d) :
    (targetM P p c ℓ).time ≤ 3 * gT V d := by
  unfold targetM
  simp only [time_bind, slotM_time]
  cases (slotM P c p (ℓ.1 ℓ.2)).val with
  | none => simp; omega
  | some x => simp only [time_bind, memSM_time]; split_ifs <;> simp <;> omega

end Elem

/-! ## 4. Grid and time bounds for `revMassM`, `revLawM`, `reqMassM`, `reqLawM` -/

section GridLaws

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

private theorem revWeightM_val (d : ℕ) (κ c : ℚ) (b : ℕ) :
    (revWeightM d κ c b).val = c * κ ^ b / (d : ℚ) ^ b := by
  simp [revWeightM, castQ, mulQ, divQ]

private theorem revWeightM_time_le (d : ℕ) (κ c : ℚ) (b : ℕ) :
    (revWeightM d κ c b).time ≤
      b * ((b + 1) * sizeQ κ + 3) ^ 2 + (sizeN d + 1) +
      b * ((b + 1) * (sizeN d + 1) + 3) ^ 2 +
      (sizeQ c + b * sizeQ κ + 3) ^ 2 +
      (sizeQ c + b * sizeQ κ + b * (sizeN d + 1) + 5) ^ 2 := by
  unfold revWeightM
  simp only [time_bind, powQ_val, castQ, mulQ, divQ, time_charge, val_charge]
  have h1 := powQ_time κ b
  have h2 := powQ_time (d : ℚ) b
  rw [sizeQ_natCast] at h2
  have hsk := sizeQ_pow_le κ b
  have hsd : sizeQ ((d : ℚ) ^ b) ≤ b * (sizeN d + 1) + 2 := by
    simpa [sizeQ_natCast, sizeN] using sizeQ_pow_le (d : ℚ) b
  have hsx : sizeQ (c * κ ^ b) ≤ sizeQ c + b * sizeQ κ + 2 :=
    (sizeQ_mul_le c (κ ^ b)).trans (by omega)
  have h3 : (sizeQ c + sizeQ (κ ^ b) + 1) ^ 2 ≤ (sizeQ c + b * sizeQ κ + 3) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have h4 : (sizeQ (c * κ ^ b) + sizeQ ((d : ℚ) ^ b) + 1) ^ 2 ≤
      (sizeQ c + b * sizeQ κ + b * (sizeN d + 1) + 5) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  simp only [sizeN] at *
  omega

private theorem rev_term_onGrid (d H : ℕ) (κ c : ℚ) {b m : ℕ} (hb1 : 1 ≤ b) (hbH : b ≤ H)
    (hm : m ≤ (d + 1) ^ H) :
    OnGrid (c.den * (κ.den * max d 1) ^ H)
      ((d + 1) ^ H * c.num.natAbs * (κ.num.natAbs + 1) ^ H)
      ((m : ℚ) * (c * κ ^ b / (d : ℚ) ^ b)) := by
  by_cases hd : d = 0
  · subst hd
    rw [Nat.cast_zero, zero_pow (by omega : b ≠ 0), div_zero, mul_zero]
    exact OnGrid.zero.mono (Nat.zero_le _)
  · have hmax : max d 1 = d := Nat.max_eq_left (by omega)
    rw [hmax]
    have hH : b + (H - b) = H := Nat.add_sub_of_le hbH
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    have hdiv : (c * κ ^ b / (d : ℚ) ^ b) * (d : ℚ) ^ b = c * κ ^ b :=
      div_mul_cancel₀ _ (pow_ne_zero b hd0)
    have hκb : κ ^ b * (κ.den : ℚ) ^ b = (κ.num : ℚ) ^ b := by
      rw [← mul_pow, Rat.mul_den_eq_num]
    have hpowH : ((κ.den : ℚ) * (d : ℚ)) ^ H =
        (κ.den : ℚ) ^ b * (κ.den : ℚ) ^ (H - b) * ((d : ℚ) ^ b * (d : ℚ) ^ (H - b)) := by
      conv_lhs => rw [← hH]
      rw [mul_pow, pow_add, pow_add]
    refine ⟨(m : ℤ) * c.num * κ.num ^ b * ((κ.den ^ (H - b) * d ^ (H - b) : ℕ) : ℤ), ?_, ?_⟩
    · calc (m : ℚ) * (c * κ ^ b / (d : ℚ) ^ b) * ((c.den * (κ.den * d) ^ H : ℕ) : ℚ)
          = (m : ℚ) * ((c * κ ^ b / (d : ℚ) ^ b) * (d : ℚ) ^ b) * (c.den : ℚ) *
              (κ.den : ℚ) ^ b * ((κ.den : ℚ) ^ (H - b) * (d : ℚ) ^ (H - b)) := by
            push_cast; rw [hpowH]; ring
        _ = (m : ℚ) * (c * (c.den : ℚ)) * (κ ^ b * (κ.den : ℚ) ^ b) *
              ((κ.den : ℚ) ^ (H - b) * (d : ℚ) ^ (H - b)) := by
            rw [hdiv]; ring
        _ = (((m : ℤ) * c.num * κ.num ^ b *
              ((κ.den ^ (H - b) * d ^ (H - b) : ℕ) : ℤ) : ℤ) : ℚ) := by
            rw [Rat.mul_den_eq_num, hκb]; push_cast; ring
    · have h1d : (1 : ℚ) ≤ (d : ℚ) ^ b :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega))
      have hκle : |κ| ^ b ≤ ((κ.num.natAbs + 1 : ℕ) : ℚ) ^ H := by
        calc |κ| ^ b ≤ ((κ.num.natAbs + 1 : ℕ) : ℚ) ^ b :=
              pow_le_pow_left₀ (abs_nonneg κ)
                ((abs_rat_le_num_natAbs κ).trans (by push_cast; linarith)) b
          _ ≤ ((κ.num.natAbs + 1 : ℕ) : ℚ) ^ H :=
              pow_le_pow_right₀ (by push_cast; linarith) hbH
      have hterm : |c * κ ^ b / (d : ℚ) ^ b| ≤
          (c.num.natAbs : ℚ) * ((κ.num.natAbs + 1 : ℕ) : ℚ) ^ H := by
        rw [abs_div, abs_mul, abs_pow, abs_of_pos (lt_of_lt_of_le zero_lt_one h1d)]
        refine (div_le_self (by positivity) h1d).trans ?_
        exact mul_le_mul (abs_rat_le_num_natAbs c) hκle (by positivity) (Nat.cast_nonneg _)
      push_cast at hterm
      rw [abs_mul, Nat.abs_cast]
      push_cast
      rw [mul_assoc]
      exact mul_le_mul (by exact_mod_cast hm) hterm (abs_nonneg _) (by positivity)

private theorem gsz_rev_le (d H : ℕ) (κ c : ℚ) :
    gsz (c.den * (κ.den * max d 1) ^ H)
      (H * ((d + 1) ^ H * c.num.natAbs * (κ.num.natAbs + 1) ^ H)) ≤
      (H + 1) * (Nat.size (d + 1) + Nat.size c.num.natAbs + Nat.size (κ.num.natAbs + 1) +
        2 * Nat.size c.den + 2 * Nat.size (κ.den * max d 1) + 5) := by
  unfold gsz
  have hD : Nat.size (c.den * (κ.den * max d 1) ^ H) ≤
      Nat.size c.den + H * Nat.size (κ.den * max d 1) + 1 :=
    (size_mul_le _ _).trans (Nat.add_le_add_left (size_pow_le _ _) _)
  have hB : Nat.size ((d + 1) ^ H * c.num.natAbs * (κ.num.natAbs + 1) ^ H) ≤
      H * Nat.size (d + 1) + Nat.size c.num.natAbs + H * Nat.size (κ.num.natAbs + 1) + 2 := by
    have h1 := size_mul_le ((d + 1) ^ H * c.num.natAbs) ((κ.num.natAbs + 1) ^ H)
    have h2 := size_mul_le ((d + 1) ^ H) c.num.natAbs
    have h3 := size_pow_le (d + 1) H
    have h4 := size_pow_le (κ.num.natAbs + 1) H
    omega
  have hBD : Nat.size (H * ((d + 1) ^ H * c.num.natAbs * (κ.num.natAbs + 1) ^ H) *
      (c.den * (κ.den * max d 1) ^ H)) ≤
      H + (H * Nat.size (d + 1) + Nat.size c.num.natAbs + H * Nat.size (κ.num.natAbs + 1) + 2) +
      (Nat.size c.den + H * Nat.size (κ.den * max d 1) + 1) := by
    have h1 := size_mul_le (H * ((d + 1) ^ H * c.num.natAbs * (κ.num.natAbs + 1) ^ H))
      (c.den * (κ.den * max d 1) ^ H)
    have h2 := size_mul_le H ((d + 1) ^ H * c.num.natAbs * (κ.num.natAbs + 1) ^ H)
    have h3 := size_le_self H
    omega
  nlinarith

private theorem req_term_onGrid (d B Q : ℕ) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Q) :
    OnGrid ((max B 1) ^ Q) ((d + 2) ^ Q) (((d : ℚ) + 2) ^ q / (B : ℚ) ^ q) := by
  by_cases hB : B = 0
  · subst hB
    rw [Nat.cast_zero, zero_pow (by omega : q ≠ 0), div_zero]
    exact OnGrid.zero.mono (Nat.zero_le _)
  · have hmax : max B 1 = B := Nat.max_eq_left (by omega)
    rw [hmax]
    have hQ : q + (Q - q) = Q := Nat.add_sub_of_le hqQ
    have hB0 : (B : ℚ) ≠ 0 := by exact_mod_cast hB
    have hdiv : ((d : ℚ) + 2) ^ q / (B : ℚ) ^ q * (B : ℚ) ^ q = ((d : ℚ) + 2) ^ q :=
      div_mul_cancel₀ _ (pow_ne_zero q hB0)
    have hpowQ : (B : ℚ) ^ Q = (B : ℚ) ^ q * (B : ℚ) ^ (Q - q) := by
      conv_lhs => rw [← hQ]
      rw [pow_add]
    refine ⟨(((d + 2) ^ q * B ^ (Q - q) : ℕ) : ℤ), ?_, ?_⟩
    · calc ((d : ℚ) + 2) ^ q / (B : ℚ) ^ q * ((B ^ Q : ℕ) : ℚ)
          = ((d : ℚ) + 2) ^ q / (B : ℚ) ^ q * (B : ℚ) ^ q * (B : ℚ) ^ (Q - q) := by
            push_cast; rw [hpowQ]; ring
        _ = ((d : ℚ) + 2) ^ q * (B : ℚ) ^ (Q - q) := by rw [hdiv]
        _ = ((((d + 2) ^ q * B ^ (Q - q) : ℕ) : ℤ) : ℚ) := by push_cast; ring
    · have h1B : (1 : ℚ) ≤ (B : ℚ) ^ q :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))
      rw [abs_of_nonneg (by positivity)]
      refine (div_le_self (by positivity) h1B).trans ?_
      push_cast
      exact pow_le_pow_right₀ (by linarith) hqQ

private theorem req_inv_onGrid (B Q : ℕ) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Q) :
    OnGrid ((max B 1) ^ Q) 1 (1 / (B : ℚ) ^ q) := by
  by_cases hB : B = 0
  · subst hB
    rw [Nat.cast_zero, zero_pow (by omega : q ≠ 0), div_zero]
    exact OnGrid.zero.mono (Nat.zero_le _)
  · have hmax : max B 1 = B := Nat.max_eq_left (by omega)
    rw [hmax]
    have hQ : q + (Q - q) = Q := Nat.add_sub_of_le hqQ
    have hB0 : (B : ℚ) ≠ 0 := by exact_mod_cast hB
    have hdiv : (1 : ℚ) / (B : ℚ) ^ q * (B : ℚ) ^ q = 1 :=
      div_mul_cancel₀ _ (pow_ne_zero q hB0)
    have hpowQ : (B : ℚ) ^ Q = (B : ℚ) ^ q * (B : ℚ) ^ (Q - q) := by
      conv_lhs => rw [← hQ]
      rw [pow_add]
    refine ⟨((B ^ (Q - q) : ℕ) : ℤ), ?_, ?_⟩
    · calc (1 : ℚ) / (B : ℚ) ^ q * ((B ^ Q : ℕ) : ℚ)
          = (1 : ℚ) / (B : ℚ) ^ q * (B : ℚ) ^ q * (B : ℚ) ^ (Q - q) := by
            push_cast; rw [hpowQ]; ring
        _ = (((B ^ (Q - q) : ℕ) : ℤ) : ℚ) := by rw [hdiv, one_mul]; push_cast; rfl
    · have h1B : (1 : ℚ) ≤ (B : ℚ) ^ q :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_self zero_le_one h1B).trans (by norm_num)

private theorem gsz_req_le (d B Q : ℕ) :
    gsz ((max B 1) ^ Q) ((Q + 1) * ((d + 2) ^ Q * (1 + Q * (d + 2) ^ Q))) ≤
      (Q + 1) * (2 * Nat.size (d + 2) + 2 * Nat.size (max B 1) + 8) := by
  unfold gsz
  have hD : Nat.size ((max B 1) ^ Q) ≤ Q * Nat.size (max B 1) + 1 := size_pow_le _ _
  have h1 := size_mul_le ((Q + 1) * ((d + 2) ^ Q * (1 + Q * (d + 2) ^ Q))) ((max B 1) ^ Q)
  have h2 := size_mul_le (Q + 1) ((d + 2) ^ Q * (1 + Q * (d + 2) ^ Q))
  have h3 := size_mul_le ((d + 2) ^ Q) (1 + Q * (d + 2) ^ Q)
  have h4 := size_add_le 1 (Q * (d + 2) ^ Q)
  have h5 := size_mul_le Q ((d + 2) ^ Q)
  have h6 := size_pow_le (d + 2) Q
  have h7 := size_le_self (Q + 1)
  have h8 := size_le_self Q
  rw [size_one] at h4
  nlinarith

/-- Unified `revLawM` time bound under a single base `P ≥ 2` dominating all parameters. -/
private theorem revLawM_time_le_pow (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (p : Option V)
    (u : V) (T : List V) {B : ℕ} (hB2 : 2 ≤ B) (hG : gT V d ≤ B) (hH : H ≤ B)
    (hE : (d + 1) ^ H ≤ B) (hd : d + 2 ≤ B)
    (hsz : sizeQ κ + sizeQ c + sizeN d + 10 ≤ B)
    (hK : Nat.size (d + 1) + Nat.size c.num.natAbs + Nat.size (κ.num.natAbs + 1) +
        2 * Nat.size c.den + 2 * Nat.size (κ.den * max d 1) + 5 ≤ B) :
    (revLawM P H κ c p u T).time ≤ B ^ 22 := by
  have hB1 : 1 ≤ B := by omega
  have hpowB : ∀ b ≤ H, (d + 1) ^ b ≤ B := fun b hb =>
    (Nat.pow_le_pow_right (by omega) hb).trans hE
  have hsp : ∀ b ≤ H, (simplePathsCM P p u b).time ≤ B ^ 9 := by
    intro b hb
    have ht := (simplePathsCM_bounds P p u b).2.2
    have hpb := hpowB b hb
    have h1 : (2 * d + 4) * gT V d ≤ 2 * B ^ 2 := by nlinarith only [hd, hG]
    have h2 : (d + 1) * ((b + 1) * (gT V d + 1) + 2) ≤ 6 * B ^ 3 := by
      have h2a : (b + 1) * (gT V d + 1) + 2 ≤ 6 * B ^ 2 := by nlinarith only [hb, hH, hG, hB2]
      calc (d + 1) * ((b + 1) * (gT V d + 1) + 2) ≤ B * (6 * B ^ 2) := Nat.mul_le_mul (by omega) h2a
        _ = 6 * B ^ 3 := by ring
    have h3 : (2 * d + 4) * gT V d + 2 * d + 5 + (d + 1) * ((b + 1) * (gT V d + 1) + 2) ≤
        11 * B ^ 3 := by
      have hB13 : B ≤ B ^ 3 := by
        calc B = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by omega)
      have hB23 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by omega)
      omega
    have h4 : b * (d + 1) ^ b ≤ B ^ 2 := by nlinarith only [hb, hH, hpb]
    have h5 : b * (d + 1) ^ b *
        ((2 * d + 4) * gT V d + 2 * d + 5 + (d + 1) * ((b + 1) * (gT V d + 1) + 2)) ≤
        11 * B ^ 5 := by
      calc _ ≤ B ^ 2 * (11 * B ^ 3) := Nat.mul_le_mul h4 h3
        _ = 11 * B ^ 5 := by ring
    have h6 : (d + 1) ^ b * (b + 3) + 1 ≤ 5 * B ^ 2 := by nlinarith only [hb, hH, hpb, hB2]
    have h7 : (simplePathsCM P p u b).time ≤ 16 * B ^ 5 := by
      have : 5 * B ^ 2 ≤ 5 * B ^ 5 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right hB1 (by omega))
      omega
    exact h7.trans (mul_pow_le hB2 (show 16 ≤ 2 ^ 4 by norm_num))
  have hrw : ∀ b ≤ H, (revWeightM d κ c b).time ≤ B ^ 13 := by
    intro b hb
    have ht := revWeightM_time_le d κ c b
    have h1 : (b + 1) * sizeQ κ + 3 ≤ 5 * B ^ 2 := by nlinarith only [hb, hH, hsz, hB2]
    have h2 : (b + 1) * (sizeN d + 1) + 3 ≤ 5 * B ^ 2 := by nlinarith only [hb, hH, hsz, hB2]
    have h3 : sizeQ c + b * sizeQ κ + 3 ≤ 5 * B ^ 2 := by nlinarith only [hb, hH, hsz, hB2]
    have h4 : sizeQ c + b * sizeQ κ + b * (sizeN d + 1) + 5 ≤ 8 * B ^ 2 := by
      nlinarith only [hb, hH, hsz, hB2]
    have p1 : ((b + 1) * sizeQ κ + 3) ^ 2 ≤ 25 * B ^ 4 := by
      calc _ ≤ (5 * B ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 25 * B ^ 4 := by ring
    have p2 : ((b + 1) * (sizeN d + 1) + 3) ^ 2 ≤ 25 * B ^ 4 := by
      calc _ ≤ (5 * B ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = 25 * B ^ 4 := by ring
    have p3 : (sizeQ c + b * sizeQ κ + 3) ^ 2 ≤ 25 * B ^ 4 := by
      calc _ ≤ (5 * B ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
        _ = 25 * B ^ 4 := by ring
    have p4 : (sizeQ c + b * sizeQ κ + b * (sizeN d + 1) + 5) ^ 2 ≤ 64 * B ^ 4 := by
      calc _ ≤ (8 * B ^ 2) ^ 2 := Nat.pow_le_pow_left h4 2
        _ = 64 * B ^ 4 := by ring
    have q1 : b * ((b + 1) * sizeQ κ + 3) ^ 2 ≤ 25 * B ^ 5 := by
      calc _ ≤ B * (25 * B ^ 4) := Nat.mul_le_mul (by omega) p1
        _ = 25 * B ^ 5 := by ring
    have q2 : b * ((b + 1) * (sizeN d + 1) + 3) ^ 2 ≤ 25 * B ^ 5 := by
      calc _ ≤ B * (25 * B ^ 4) := Nat.mul_le_mul (by omega) p2
        _ = 25 * B ^ 5 := by ring
    have hB45 : B ^ 4 ≤ B ^ 5 := Nat.pow_le_pow_right hB1 (by omega)
    have hB15 : B ≤ B ^ 5 := by
      calc B = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ 5 := Nat.pow_le_pow_right hB1 (by omega)
    have htot : (revWeightM d κ c b).time ≤ 140 * B ^ 5 := by omega
    exact htot.trans (mul_pow_le hB2 (show 140 ≤ 2 ^ 8 by norm_num))
  -- Grid parameters for `revMassM`
  set Dg := c.den * (κ.den * max d 1) ^ H
  set Bg := (d + 1) ^ H * c.num.natAbs * (κ.num.natAbs + 1) ^ H
  have hDg : 0 < Dg := by
    dsimp [Dg]
    exact Nat.mul_pos c.den_pos (pow_pos (Nat.mul_pos κ.den_pos (by omega)) H)
  have hgsz : gsz Dg (H * Bg) ≤ 2 * B ^ 2 := by
    have h0 := gsz_rev_le d H κ c
    have h1 : (H + 1) * (Nat.size (d + 1) + Nat.size c.num.natAbs + Nat.size (κ.num.natAbs + 1) +
        2 * Nat.size c.den + 2 * Nat.size (κ.den * max d 1) + 5) ≤ (B + 1) * B :=
      Nat.mul_le_mul (by omega) hK
    nlinarith only [h0, h1, hB2]
  -- Body of `revMassM`
  let body : ℕ → TimeM ℚ := fun b => do
    let L ← simplePathsCM P p u b
    let b2 ← addN b 2
    let ce ← mulN b2 (gT V d)
    let D ← dedupL ce L
    let m ← lengthL D
    let mq ← castQ m
    let w ← revWeightM d κ c b
    mulQ mq w
  have hbody_grid : ∀ b ∈ (lensM H).val, OnGrid Dg Bg (body b).val := by
    intro b hb
    obtain ⟨hb1, hbH⟩ := (lensM_bounds H).2.1 b hb
    have hval : (body b).val =
        ((((simplePathsCM P p u b).val.dedup).length : ℕ) : ℚ) * (c * κ ^ b / (d : ℚ) ^ b) := by
      simp [body, addN, mulN, dedupL_val, lengthL, castQ, revWeightM_val, mulQ]
    rw [hval]
    have hm : ((simplePathsCM P p u b).val.dedup).length ≤ (d + 1) ^ H :=
      (List.dedup_sublist _).length_le.trans
        ((simplePathsCM_bounds P p u b).1.trans (Nat.pow_le_pow_right (by omega) hbH))
    exact rev_term_onGrid d H κ c hb1 hbH hm
  have hbody_time : ∀ b ∈ (lensM H).val, (body b).time ≤ B ^ 15 := by
    intro b hb
    obtain ⟨hb1, hbH⟩ := (lensM_bounds H).2.1 b hb
    have hpb := hpowB b hbH
    have hLlen : (simplePathsCM P p u b).val.length ≤ B :=
      (simplePathsCM_bounds P p u b).1.trans hpb
    have hDlen : ((simplePathsCM P p u b).val.dedup).length ≤ B :=
      (List.dedup_sublist _).length_le.trans hLlen
    have t1 : (simplePathsCM P p u b).time ≤ B ^ 9 := hsp b hbH
    have t2 : (addN b 2).time ≤ 3 * B := by
      simp only [addN, time_charge, sizeN]
      have h2 : Nat.size 2 = 2 := by decide
      have := size_le_self b; omega
    have t3 : (mulN (b + 2) (gT V d)).time ≤ 16 * B ^ 2 := by
      simp only [mulN, time_charge, sizeN]
      have h1 := size_le_self (b + 2); have h2 := size_le_self (gT V d)
      calc (Nat.size (b + 2) + Nat.size (gT V d) + 1) ^ 2 ≤ (4 * B) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
        _ = 16 * B ^ 2 := by ring
    have hce : (b + 2) * gT V d ≤ 2 * B ^ 2 := by nlinarith only [hbH, hH, hG, hB2]
    have t4 : (dedupL ((b + 2) * gT V d) (simplePathsCM P p u b).val).time ≤ 16 * B ^ 4 := by
      refine (dedupL_time_le _ _).trans ?_
      have h1 : ((simplePathsCM P p u b).val.length + 1) ^ 2 ≤ 4 * B ^ 2 := by
        calc _ ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * B ^ 2 := by ring
      have h2 : (b + 2) * gT V d + 2 ≤ 4 * B ^ 2 := by nlinarith only [hce, hB2]
      calc _ ≤ (4 * B ^ 2) * (4 * B ^ 2) := Nat.mul_le_mul h1 h2
        _ = 16 * B ^ 4 := by ring
    have t5 : (lengthL ((simplePathsCM P p u b).val.dedup)).time ≤ 2 * B := by
      simp only [lengthL, time_charge]; omega
    have t6 : (castQ ((simplePathsCM P p u b).val.dedup).length).time ≤ 2 * B := by
      simp only [castQ, time_charge, sizeN]; have := size_le_self ((simplePathsCM P p u b).val.dedup).length; omega
    have t7 : (revWeightM d κ c b).time ≤ B ^ 13 := hrw b hbH
    have hsmq : sizeQ (((simplePathsCM P p u b).val.dedup).length : ℚ) ≤ 2 * B := by
      rw [sizeQ_natCast]; have := size_le_self ((simplePathsCM P p u b).val.dedup).length; omega
    have hsw : sizeQ (c * κ ^ b / (d : ℚ) ^ b) ≤ 4 * B ^ 2 := by
      have h1 := sizeQ_div_le (c * κ ^ b) ((d : ℚ) ^ b)
      have h2 := sizeQ_mul_le c (κ ^ b)
      have h3 := sizeQ_pow_le κ b
      have h4 : sizeQ ((d : ℚ) ^ b) ≤ b * (sizeN d + 1) + 2 := by
        simpa [sizeQ_natCast, sizeN] using sizeQ_pow_le (d : ℚ) b
      nlinarith only [h1, h2, h3, h4, hbH, hH, hsz, hB2]
    have t8 : (mulQ (((simplePathsCM P p u b).val.dedup).length : ℚ)
        (c * κ ^ b / (d : ℚ) ^ b)).time ≤ 64 * B ^ 4 := by
      simp only [mulQ, time_charge]
      calc (sizeQ (((simplePathsCM P p u b).val.dedup).length : ℚ) +
            sizeQ (c * κ ^ b / (d : ℚ) ^ b) + 1) ^ 2
          ≤ (8 * B ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith only [hsmq, hsw, hB2]) 2
        _ = 64 * B ^ 4 := by ring
    have hbt : (body b).time ≤ B ^ 9 + B ^ 13 + 3 * B + 16 * B ^ 2 + 16 * B ^ 4 + 2 * B + 2 * B +
        64 * B ^ 4 := by
      have hb2_v : (addN b 2).val = b + 2 := rfl
      have hce_v : (mulN (b + 2) (gT V d)).val = (b + 2) * gT V d := rfl
      have hm_v : (lengthL ((simplePathsCM P p u b).val.dedup)).val =
          ((simplePathsCM P p u b).val.dedup).length := rfl
      have hmq_v : (castQ ((simplePathsCM P p u b).val.dedup).length).val =
          (((simplePathsCM P p u b).val.dedup).length : ℚ) := rfl
      simp only [body, time_bind, hb2_v, hce_v, dedupL_val, hm_v, hmq_v, revWeightM_val]
      omega
    have hB13 : B ^ 9 ≤ B ^ 13 := Nat.pow_le_pow_right hB1 (by omega)
    have hB413 : B ^ 4 ≤ B ^ 13 := Nat.pow_le_pow_right hB1 (by omega)
    have hB24 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB1 (by omega)
    have hB14 : B ≤ B ^ 4 := by
      calc B = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ 4 := Nat.pow_le_pow_right hB1 (by omega)
    have hrest : 3 * B + 16 * B ^ 2 + 16 * B ^ 4 + 2 * B + 2 * B + 64 * B ^ 4 ≤ B ^ 13 := by
      have : 3 * B + 16 * B ^ 2 + 16 * B ^ 4 + 2 * B + 2 * B + 64 * B ^ 4 ≤ 103 * B ^ 4 := by omega
      exact this.trans ((mul_pow_le hB2 (show 103 ≤ 2 ^ 7 by norm_num)).trans
        (Nat.pow_le_pow_right hB1 (by omega)))
    have hsum : (body b).time ≤ 3 * B ^ 13 := by omega
    exact hsum.trans (mul_pow_le hB2 (show 3 ≤ 2 ^ 2 by norm_num))
  -- Bounds for `revMassM`
  have hMgrid : OnGrid Dg (H * Bg) (revMassM P H κ c p u).val := by
    have hval : (revMassM P H κ c p u).val =
        ((lensM H).val.map fun b => (body b).val).sum := by
      simp [revMassM, body]
    rw [hval]
    have hls := OnGrid.list_sum (D := Dg) (B := Bg) (l := (lensM H).val.map fun b => (body b).val)
      (fun x hx => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        exact hbody_grid b hb)
    simpa [(lensM_bounds H).1] using hls
  have hsM : sizeQ (revMassM P H κ c p u).val ≤ 2 * B ^ 2 :=
    (hMgrid.sizeQ_le hDg).trans hgsz
  have hMtime : (revMassM P H κ c p u).time ≤ B ^ 18 := by
    have hsum := sumL_time_grid body (lensM H).val hDg hbody_time hbody_grid
    rw [(lensM_bounds H).1] at hsum
    have hlen_t : (lensM H).time ≤ 5 * B ^ 2 := by
      have h0 := (lensM_bounds H).2.2; nlinarith only [h0, hH, hB2]
    have hgsz2 : (2 * gsz Dg (H * Bg) + 1) ^ 2 ≤ 25 * B ^ 4 := by
      calc _ ≤ (5 * B ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith only [hgsz, hB2]) 2
        _ = 25 * B ^ 4 := by ring
    have h25 : 25 * B ^ 4 ≤ B ^ 15 :=
      (mul_pow_le hB2 (show 25 ≤ 2 ^ 5 by norm_num)).trans (Nat.pow_le_pow_right hB1 (by omega))
    have hsum2 : (sumL body (lensM H).val).time ≤ 2 * B ^ 16 := by
      calc (sumL body (lensM H).val).time
          ≤ H * (B ^ 15 + 25 * B ^ 4) := hsum.trans (Nat.mul_le_mul_left H (Nat.add_le_add_left hgsz2 _))
        _ ≤ B * (2 * B ^ 15) := Nat.mul_le_mul hH (by omega)
        _ = 2 * B ^ 16 := by ring
    have hlt5 : 5 * B ^ 2 ≤ B ^ 16 :=
      (mul_pow_le hB2 (show 5 ≤ 2 ^ 3 by norm_num)).trans (Nat.pow_le_pow_right hB1 (by omega))
    have htot : (revMassM P H κ c p u).time ≤ 3 * B ^ 16 := by
      show (lensM H).time + (sumL body (lensM H).val).time ≤ 3 * B ^ 16
      omega
    exact htot.trans (mul_pow_le hB2 (show 3 ≤ 2 ^ 2 by norm_num))
  -- Now finish `revLawM`
  unfold revLawM
  simp only [time_bind]
  have t_n1 : (ltQ c 0).time ≤ 4 * B ^ 2 := by
    simp only [ltQ_time, sizeQ_zero]
    calc (sizeQ c + 1 + 1) ^ 2 ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * B ^ 2 := by ring
  have t_n2 : (ltQ κ 0).time ≤ 4 * B ^ 2 := by
    simp only [ltQ_time, sizeQ_zero]
    calc (sizeQ κ + 1 + 1) ^ 2 ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * B ^ 2 := by ring
  have t_n3 : (ltQ 1 (revMassM P H κ c p u).val).time ≤ 16 * B ^ 4 := by
    simp only [ltQ_time, sizeQ_one]
    calc (2 + sizeQ (revMassM P H κ c p u).val + 1) ^ 2 ≤ (4 * B ^ 2) ^ 2 :=
          Nat.pow_le_pow_left (by nlinarith only [hsM, hB2]) 2
      _ = 16 * B ^ 4 := by ring
  have t_e : (listEqM d [] T).time = 0 := by cases T <;> simp [listEqM]
  have hbranch : (if !(ltQ c 0).val && !(ltQ κ 0).val && !(ltQ 1 (revMassM P H κ c p u).val).val then
      if (listEqM d [] T).val then subQ 1 (revMassM P H κ c p u).val
      else do
        let bs ← lensM H
        let Ls ← flatMapL (fun b => simplePathsCM P p u b) bs
        let o ← findL (fun L => listEqM d L T) Ls
        match o with
        | some L => do
          let m ← lengthL L
          let m' ← subN m 1
          revWeightM d κ c m'
        | none => pure 0
    else if (listEqM d [] T).val then pure 1 else pure 0).time ≤ B ^ 18 := by
    split_ifs
    · simp only [subQ, time_charge, sizeQ_one]
      have : (2 + sizeQ (revMassM P H κ c p u).val + 1) ^ 2 ≤ 16 * B ^ 4 := by
        calc _ ≤ (4 * B ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith only [hsM, hB2]) 2
          _ = 16 * B ^ 4 := by ring
      exact this.trans ((mul_pow_le hB2 (show 16 ≤ 2 ^ 4 by norm_num)).trans
        (Nat.pow_le_pow_right hB1 (by omega)))
    · simp only [time_bind]
      have hlt_bs : (lensM H).time ≤ 5 * B ^ 2 := by
        have h0 := (lensM_bounds H).2.2; nlinarith only [h0, hH, hB2]
      have hfm_t' : (flatMapL (fun b => simplePathsCM P p u b) (lensM H).val).time ≤ B ^ 12 := by
        refine (flatMapL_time_le_mem _ _ (c := B ^ 9) fun b hb =>
          hsp b ((lensM_bounds H).2.1 b hb).2).trans ?_
        rw [(lensM_bounds H).1]
        have h1 : 1 ≤ B ^ 9 := Nat.one_le_pow 9 B hB1
        have h2 : H * (B ^ 9 + 1) + 1 ≤ 3 * B ^ 10 := by
          have : B ^ 9 ≤ B ^ 10 := Nat.pow_le_pow_right hB1 (by omega)
          have hmul : H * (B ^ 9 + 1) ≤ B * (2 * B ^ 9) := Nat.mul_le_mul hH (by omega)
          have hpow : B * (2 * B ^ 9) = 2 * B ^ 10 := by ring
          omega
        exact h2.trans (mul_pow_le hB2 (show 3 ≤ 2 ^ 2 by norm_num))
      set Ls := (flatMapL (fun b => simplePathsCM P p u b) (lensM H).val).val
      have hLs_len : Ls.length ≤ B ^ 2 := by
        simp only [Ls, flatMapL_val, List.length_flatMap]
        refine (hc_sum_map_le_mul _ _ (c := B) fun b hb =>
          (simplePathsCM_bounds P p u b).1.trans (hpowB b ((lensM_bounds H).2.1 b hb).2)).trans ?_
        rw [(lensM_bounds H).1, sq]; exact Nat.mul_le_mul_right B hH
      have hLs_mem : ∀ L ∈ Ls, L.length ≤ H + 1 := by
        intro L hL
        simp only [Ls, flatMapL_val, List.mem_flatMap] at hL
        obtain ⟨b, hb, hLb⟩ := hL
        have := (simplePathsCM_bounds P p u b).2.1 L hLb
        have := ((lensM_bounds H).2.1 b hb).2
        omega
      have hfind_t : (findL (fun L => listEqM d L T) Ls).time ≤ B ^ 8 := by
        refine (findL_time_le_mem _ Ls (c := 4 * B ^ 2) fun L hL => ?_).trans ?_
        · refine (listEqM_time_le d L T).trans ?_
          have hL0 := hLs_mem L hL
          nlinarith only [hL0, hH, hG, hB2]
        · have h1 : Ls.length * (4 * B ^ 2 + 1) + 1 ≤ 6 * B ^ 4 := by
            have h14 : 1 ≤ B ^ 4 := Nat.one_le_pow 4 B hB1
            have hmul : Ls.length * (4 * B ^ 2 + 1) ≤ B ^ 2 * (5 * B ^ 2) :=
              Nat.mul_le_mul hLs_len (by nlinarith only [hB2])
            have hpow : B ^ 2 * (5 * B ^ 2) = 5 * B ^ 4 := by ring
            omega
          exact h1.trans ((mul_pow_le hB2 (show 6 ≤ 2 ^ 3 by norm_num)).trans
            (Nat.pow_le_pow_right hB1 (by omega)))
      have hmatch_t : (match (findL (fun L => listEqM d L T) Ls).val with
          | some L => do
            let m ← lengthL L
            let m' ← subN m 1
            revWeightM d κ c m'
          | none => pure 0).time ≤ B ^ 14 := by
        cases ho : (findL (fun L => listEqM d L T) Ls).val with
        | none => simp
        | some L =>
          have hLlen : L.length ≤ H + 1 := hLs_mem L (findL_val_mem _ Ls ho)
          simp only [time_bind, lengthL, subN, time_charge, val_charge, sizeN, size_one]
          have hm' : L.length - 1 ≤ H := by omega
          have hw := hrw (L.length - 1) hm'
          have hszL : Nat.size L.length ≤ B + 1 := (size_le_self _).trans (by omega)
          have hsmall : L.length + 1 + (Nat.size L.length + 1 + 1) ≤ B ^ 13 := by
            have h4b : L.length + 1 + (Nat.size L.length + 1 + 1) ≤ 4 * B ^ 1 := by
              rw [pow_one]; omega
            exact h4b.trans ((mul_pow_le hB2 (show 4 ≤ 2 ^ 2 by norm_num)).trans
              (Nat.pow_le_pow_right hB1 (by omega)))
          calc L.length + 1 + ((Nat.size L.length + 1 + 1) + (revWeightM d κ c (L.length - 1)).time)
              ≤ B ^ 13 + B ^ 13 := by omega
            _ = 2 * B ^ 13 := by ring
            _ ≤ B ^ 14 := mul_pow_le hB2 (show 2 ≤ 2 ^ 1 by norm_num)
      have h5 : 5 * B ^ 2 ≤ B ^ 14 :=
        (mul_pow_le hB2 (show 5 ≤ 2 ^ 3 by norm_num)).trans (Nat.pow_le_pow_right hB1 (by omega))
      have h12 : B ^ 12 ≤ B ^ 14 := Nat.pow_le_pow_right hB1 (by omega)
      have h8 : B ^ 8 ≤ B ^ 14 := Nat.pow_le_pow_right hB1 (by omega)
      have hsum : (lensM H).time +
          ((flatMapL (fun b => simplePathsCM P p u b) (lensM H).val).time +
            ((findL (fun L => listEqM d L T) Ls).time +
              (match (findL (fun L => listEqM d L T) Ls).val with
              | some L => do
                let m ← lengthL L
                let m' ← subN m 1
                revWeightM d κ c m'
              | none => pure 0).time)) ≤ 4 * B ^ 14 := by omega
      exact hsum.trans ((mul_pow_le hB2 (show 4 ≤ 2 ^ 2 by norm_num)).trans
        (Nat.pow_le_pow_right hB1 (by omega)))
    · simp
    · simp
  have h18_1 : 4 * B ^ 2 + 4 * B ^ 2 + 16 * B ^ 4 ≤ B ^ 18 := by
    have : 4 * B ^ 2 + 4 * B ^ 2 + 16 * B ^ 4 ≤ 24 * B ^ 4 := by
      have : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB1 (by omega)
      omega
    exact this.trans ((mul_pow_le hB2 (show 24 ≤ 2 ^ 5 by norm_num)).trans
      (Nat.pow_le_pow_right hB1 (by omega)))
  have htot : (revMassM P H κ c p u).time +
      ((ltQ c 0).time + ((ltQ κ 0).time + ((ltQ 1 (revMassM P H κ c p u).val).time +
        ((listEqM d [] T).time +
          (if !(ltQ c 0).val && !(ltQ κ 0).val && !(ltQ 1 (revMassM P H κ c p u).val).val then
            if (listEqM d [] T).val then subQ 1 (revMassM P H κ c p u).val
            else do
              let bs ← lensM H
              let Ls ← flatMapL (fun b => simplePathsCM P p u b) bs
              let o ← findL (fun L => listEqM d L T) Ls
              match o with
              | some L => do
                let m ← lengthL L
                let m' ← subN m 1
                revWeightM d κ c m'
              | none => pure 0
          else if (listEqM d [] T).val then pure 1 else pure 0).time)))) ≤ 3 * B ^ 18 := by
    omega
  exact htot.trans ((mul_pow_le hB2 (show 3 ≤ 2 ^ 2 by norm_num)).trans
    (Nat.pow_le_pow_right hB1 (by omega)))

/-- Grid membership for `reqMassM`. -/
private theorem reqMassM_onGrid (d Bk Q : ℕ) :
    OnGrid ((max Bk 1) ^ Q) (Q * (d + 2) ^ Q) (reqMassM d Bk Q).val := by
  let f : ℕ → TimeM ℚ := fun q => do
    let x ← powQ ((d : ℚ) + 2) q
    let y ← powQ (Bk : ℚ) q
    divQ x y
  have hval : (reqMassM d Bk Q).val = ((lensM Q).val.map fun q => (f q).val).sum := by
    unfold reqMassM
    have hqs : mapL (fun j : Fin Q => addN j.val 1) (List.finRange Q) = lensM Q := rfl
    rw [hqs]
    simp only [val_bind, castQ, addQ, val_charge, sumL_val, f]
  rw [hval]
  have hls := OnGrid.list_sum (D := (max Bk 1) ^ Q) (B := (d + 2) ^ Q)
    (l := (lensM Q).val.map fun q => (f q).val) (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hq1, hqQ⟩ := (lensM_bounds Q).2.1 q hq
      have hfv : (f q).val = ((d : ℚ) + 2) ^ q / (Bk : ℚ) ^ q := by
        simp only [f, val_bind, powQ_val, divQ, val_charge]
      rw [hfv]
      exact req_term_onGrid d Bk Q hq1 hqQ)
  rw [List.length_map, (lensM_bounds Q).1] at hls
  exact hls

/-- Per-term time bound for `reqMassM`. -/
private theorem reqMass_term_time_le (d Bk Q q : ℕ) {B : ℕ} (hB2 : 2 ≤ B) (hQ : Q ≤ B)
    (hqQ : q ≤ Q) (hsz : sizeQ ((d : ℚ) + 2) + sizeQ (Bk : ℚ) + sizeN d + sizeN Bk + 10 ≤ B) :
    (do let x ← powQ ((d : ℚ) + 2) q; let y ← powQ (Bk : ℚ) q; divQ x y).time ≤ B ^ 12 := by
  have hB1 : 1 ≤ B := by omega
  simp only [time_bind, powQ_val, divQ, time_charge]
  have h1 := powQ_time ((d : ℚ) + 2) q
  have h2 := powQ_time (Bk : ℚ) q
  have h3 := sizeQ_pow_le ((d : ℚ) + 2) q
  have h4 := sizeQ_pow_le (Bk : ℚ) q
  have p1 : ((q + 1) * sizeQ ((d : ℚ) + 2) + 3) ^ 2 ≤ 25 * B ^ 4 := by
    calc _ ≤ (5 * B ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith only [hqQ, hQ, hsz, hB2]) 2
      _ = 25 * B ^ 4 := by ring
  have p2 : ((q + 1) * sizeQ (Bk : ℚ) + 3) ^ 2 ≤ 25 * B ^ 4 := by
    calc _ ≤ (5 * B ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith only [hqQ, hQ, hsz, hB2]) 2
      _ = 25 * B ^ 4 := by ring
  have q1 : q * ((q + 1) * sizeQ ((d : ℚ) + 2) + 3) ^ 2 ≤ 25 * B ^ 5 := by
    calc _ ≤ B * (25 * B ^ 4) := Nat.mul_le_mul (by omega) p1
      _ = 25 * B ^ 5 := by ring
  have q2 : q * ((q + 1) * sizeQ (Bk : ℚ) + 3) ^ 2 ≤ 25 * B ^ 5 := by
    calc _ ≤ B * (25 * B ^ 4) := Nat.mul_le_mul (by omega) p2
      _ = 25 * B ^ 5 := by ring
  have p3 : (sizeQ (((d : ℚ) + 2) ^ q) + sizeQ ((Bk : ℚ) ^ q) + 1) ^ 2 ≤ 49 * B ^ 4 := by
    calc _ ≤ (7 * B ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith only [h3, h4, hqQ, hQ, hsz, hB2]) 2
      _ = 49 * B ^ 4 := by ring
  have h45 : B ^ 4 ≤ B ^ 5 := Nat.pow_le_pow_right hB1 (by omega)
  have htot : (powQ ((d : ℚ) + 2) q).time +
      ((powQ (Bk : ℚ) q).time + (sizeQ (((d : ℚ) + 2) ^ q) + sizeQ ((Bk : ℚ) ^ q) + 1) ^ 2) ≤
      99 * B ^ 5 := by omega
  exact htot.trans (mul_pow_le hB2 (show 99 ≤ 2 ^ 7 by decide))

/-- Grid, size, and time bounds for `reqMassM` under a dominating base `B ≥ 2`. -/
private theorem reqMassM_bounds_pow (d Bk Q : ℕ) {B : ℕ} (hB2 : 2 ≤ B) (hQ : Q ≤ B)
    (hsz : sizeQ ((d : ℚ) + 2) + sizeQ (Bk : ℚ) + sizeN d + sizeN Bk + 10 ≤ B)
    (hK : 2 * Nat.size (d + 2) + 2 * Nat.size (max Bk 1) + 8 ≤ B) :
    OnGrid ((max Bk 1) ^ Q) (Q * (d + 2) ^ Q) (reqMassM d Bk Q).val ∧
      sizeQ (reqMassM d Bk Q).val ≤ 2 * B ^ 2 ∧
      (reqMassM d Bk Q).time ≤ B ^ 15 := by
  have hB1 : 1 ≤ B := by omega
  set Dg := (max Bk 1) ^ Q
  set Btop := (Q + 1) * ((d + 2) ^ Q * (1 + Q * (d + 2) ^ Q))
  have hDg : 0 < Dg := pow_pos (by omega) Q
  have hgsz_top : gsz Dg Btop ≤ 2 * B ^ 2 := by
    have h0 := gsz_req_le d Bk Q
    have h1 : (Q + 1) * (2 * Nat.size (d + 2) + 2 * Nat.size (max Bk 1) + 8) ≤ (B + 1) * B :=
      Nat.mul_le_mul (by omega) hK
    nlinarith only [h0, h1, hB2]
  have hrm_grid : OnGrid Dg (Q * (d + 2) ^ Q) (reqMassM d Bk Q).val := reqMassM_onGrid d Bk Q
  have hBtop_M : Q * (d + 2) ^ Q ≤ Btop := by
    dsimp [Btop]
    exact Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hsM : sizeQ (reqMassM d Bk Q).val ≤ 2 * B ^ 2 :=
    ((hrm_grid.sizeQ_le hDg).trans (gsz_mono le_rfl hBtop_M)).trans hgsz_top
  refine ⟨hrm_grid, hsM, ?_⟩
  have hqs_eq : mapL (fun j : Fin Q => addN j.val 1) (List.finRange Q) = lensM Q := rfl
  let f : ℕ → TimeM ℚ := fun q => do
    let x ← powQ ((d : ℚ) + 2) q
    let y ← powQ (Bk : ℚ) q
    divQ x y
  have hf_t : ∀ q ∈ (lensM Q).val, (f q).time ≤ B ^ 12 := fun q hq =>
    reqMass_term_time_le d Bk Q q hB2 hQ ((lensM_bounds Q).2.1 q hq).2 hsz
  have hf_g : ∀ q ∈ (lensM Q).val, OnGrid Dg ((d + 2) ^ Q) (f q).val := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := (lensM_bounds Q).2.1 q hq
    have hfv : (f q).val = ((d : ℚ) + 2) ^ q / (Bk : ℚ) ^ q := by
      simp only [f, val_bind, powQ_val, divQ, val_charge]
    rw [hfv]
    exact req_term_onGrid d Bk Q hq1 hqQ
  have hsum := sumL_time_grid f (lensM Q).val hDg hf_t hf_g
  rw [(lensM_bounds Q).1] at hsum
  have hgsz1 : gsz Dg (Q * (d + 2) ^ Q) ≤ 2 * B ^ 2 :=
    (gsz_mono le_rfl hBtop_M).trans hgsz_top
  have hgsz2 : (2 * gsz Dg (Q * (d + 2) ^ Q) + 1) ^ 2 ≤ 25 * B ^ 4 := by
    calc _ ≤ (5 * B ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith only [hgsz1, hB2]) 2
      _ = 25 * B ^ 4 := by ring
  have h25 : 25 * B ^ 4 ≤ B ^ 12 :=
    (mul_pow_le hB2 (show 25 ≤ 2 ^ 5 by decide)).trans (Nat.pow_le_pow_right hB1 (by omega))
  have hsum2 : (sumL f (lensM Q).val).time ≤ 2 * B ^ 13 := by
    calc (sumL f (lensM Q).val).time
        ≤ Q * (B ^ 12 + 25 * B ^ 4) := hsum.trans (Nat.mul_le_mul_left Q (Nat.add_le_add_left hgsz2 _))
      _ ≤ B * (2 * B ^ 12) := Nat.mul_le_mul hQ (by omega)
      _ = 2 * B ^ 13 := by ring
  have hqs_t : (lensM Q).time ≤ 5 * B ^ 2 := by
    have h0 := (lensM_bounds Q).2.2; nlinarith only [h0, hQ, hB2]
  have hpre : (castQ d).time + ((addQ (d : ℚ) 2).time + (castQ Bk).time) ≤ 9 * B ^ 2 := by
    simp only [castQ, addQ, time_charge]
    have hsd : sizeQ (d : ℚ) ≤ B := by
      rw [sizeQ_natCast]; simp only [sizeN] at hsz; omega
    have h1 : (sizeQ (d : ℚ) + sizeQ 2 + 1) ^ 2 ≤ 4 * B ^ 2 := by
      rw [sizeQ_two]
      calc (sizeQ (d : ℚ) + 3 + 1) ^ 2 ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * B ^ 2 := by ring
    nlinarith only [h1, hsz, hB2]
  have h14 : 5 * B ^ 2 + 9 * B ^ 2 ≤ B ^ 13 := by
    have : 5 * B ^ 2 + 9 * B ^ 2 = 14 * B ^ 2 := by ring
    rw [this]
    exact (mul_pow_le hB2 (show 14 ≤ 2 ^ 4 by decide)).trans (Nat.pow_le_pow_right hB1 (by omega))
  have hreq_eq : (reqMassM d Bk Q).time =
      (lensM Q).time + ((castQ d).time + ((addQ (d : ℚ) 2).time +
        ((castQ Bk).time + (sumL f (lensM Q).val).time))) := by
    unfold reqMassM
    rw [hqs_eq]
    have hcd : (castQ d).val = (d : ℚ) := rfl
    have ha2 : (addQ (d : ℚ) 2).val = (d : ℚ) + 2 := rfl
    have hcb : (castQ Bk).val = (Bk : ℚ) := rfl
    simp only [time_bind, hcd, ha2, hcb, f]
  rw [hreq_eq]
  have htot : (lensM Q).time + ((castQ d).time + ((addQ (d : ℚ) 2).time +
      ((castQ Bk).time + (sumL f (lensM Q).val).time))) ≤ 3 * B ^ 13 := by omega
  exact htot.trans (mul_pow_le hB2 (show 3 ≤ 2 ^ 2 by decide))

/-- Grid and time bounds for `reqLabLawM` under a dominating base `B ≥ 2`. -/
private theorem reqLabLawM_bounds_pow (d Bk Q : ℕ) {M : ℚ} {q B : ℕ} (hB2 : 2 ≤ B) (hQ : Q ≤ B)
    (hq : q ≤ Q) (hsz : sizeQ ((d : ℚ) + 2) + sizeQ (Bk : ℚ) + sizeN d + sizeN Bk + 10 ≤ B)
    (hrm_grid : OnGrid ((max Bk 1) ^ Q) (Q * (d + 2) ^ Q) M) (hsM : sizeQ M ≤ 2 * B ^ 2) :
    OnGrid ((max Bk 1) ^ Q) (1 + Q * (d + 2) ^ Q) (reqLabLawM Bk M q).val ∧
      (reqLabLawM Bk M q).time ≤ B ^ 13 := by
  have hB1 : 1 ≤ B := by omega
  constructor
  · unfold reqLabLawM
    by_cases hg : 1 < M <;> by_cases hz : q = 0
    · simp only [val_bind, ltQ_val, eqN_val, hg, hz, decide_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, val_pure]
      exact OnGrid.natCast (Nat.le_add_right _ _)
    · simp only [val_bind, ltQ_val, eqN_val, hg, hz, decide_true, decide_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, val_pure]
      exact OnGrid.zero.mono (Nat.zero_le _)
    · simp only [val_bind, ltQ_val, eqN_val, hg, hz, decide_true, decide_false, Bool.not_false,
        ↓reduceIte, subQ, val_charge]
      have h1 : OnGrid ((max Bk 1) ^ Q) 1 (1 : ℚ) := by
        simpa using (OnGrid.natCast (D := (max Bk 1) ^ Q) (le_refl 1))
      exact h1.sub hrm_grid
    · simp only [val_bind, ltQ_val, eqN_val, hg, hz, decide_false, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, castQ, powQ_val, divQ, val_charge]
      exact (req_inv_onGrid Bk Q (by omega) hq).mono (Nat.le_add_right _ _)
  · unfold reqLabLawM
    simp only [time_bind, ltQ_time, eqN_time, sizeQ_one, sizeN, Nat.size_zero]
    have ht1 : (2 + sizeQ M + 1) ^ 2 ≤ 16 * B ^ 4 := by
      calc _ ≤ (4 * B ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith only [hsM, hB2]) 2
        _ = 16 * B ^ 4 := by ring
    have ht2 : Nat.size q + 0 + 1 ≤ 2 * B := by have := size_le_self q; omega
    have hbr : (if !(ltQ 1 M).val then
        if (eqN q 0).val then subQ 1 M
        else do
          let bq ← castQ Bk
          let y ← powQ bq q
          divQ 1 y
      else if (eqN q 0).val then pure 1 else pure 0).time ≤ B ^ 12 := by
      split_ifs
      · simp only [subQ, time_charge, sizeQ_one]
        exact ht1.trans ((mul_pow_le hB2 (show 16 ≤ 2 ^ 4 by norm_num)).trans
          (Nat.pow_le_pow_right hB1 (by omega)))
      · simp only [time_bind, castQ, powQ_val, divQ, time_charge, val_charge, sizeQ_one]
        have hp := powQ_time (Bk : ℚ) q
        have hs := sizeQ_pow_le (Bk : ℚ) q
        have p1 : ((q + 1) * sizeQ (Bk : ℚ) + 3) ^ 2 ≤ 25 * B ^ 4 := by
          calc _ ≤ (5 * B ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith only [hq, hQ, hsz, hB2]) 2
            _ = 25 * B ^ 4 := by ring
        have q1 : q * ((q + 1) * sizeQ (Bk : ℚ) + 3) ^ 2 ≤ 25 * B ^ 5 := by
          calc _ ≤ B * (25 * B ^ 4) := Nat.mul_le_mul (by omega) p1
            _ = 25 * B ^ 5 := by ring
        have p2 : (2 + sizeQ ((Bk : ℚ) ^ q) + 1) ^ 2 ≤ 25 * B ^ 4 := by
          calc _ ≤ (5 * B ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith only [hs, hq, hQ, hsz, hB2]) 2
            _ = 25 * B ^ 4 := by ring
        have hB45 : B ^ 4 ≤ B ^ 5 := Nat.pow_le_pow_right hB1 (by omega)
        have hB15 : B ≤ B ^ 5 := by
          calc B = B ^ 1 := (pow_one B).symm
            _ ≤ B ^ 5 := Nat.pow_le_pow_right hB1 (by omega)
        have htot : sizeN Bk + 1 + ((powQ (Bk : ℚ) q).time + (2 + sizeQ ((Bk : ℚ) ^ q) + 1) ^ 2) ≤
            51 * B ^ 5 := by omega
        exact htot.trans ((mul_pow_le hB2 (show 51 ≤ 2 ^ 6 by norm_num)).trans
          (Nat.pow_le_pow_right hB1 (by omega)))
      · simp
      · simp
    have hpre : 16 * B ^ 4 + 2 * B ≤ B ^ 12 := by
      have : B ≤ B ^ 4 := by
        calc B = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ 4 := Nat.pow_le_pow_right hB1 (by omega)
      have : 16 * B ^ 4 + 2 * B ≤ 18 * B ^ 4 := by omega
      exact this.trans ((mul_pow_le hB2 (show 18 ≤ 2 ^ 5 by norm_num)).trans
        (Nat.pow_le_pow_right hB1 (by omega)))
    have htot : (2 + sizeQ M + 1) ^ 2 + (Nat.size q + 0 + 1 +
        (if !(ltQ 1 M).val then
          if (eqN q 0).val then subQ 1 M
          else do
            let bq ← castQ Bk
            let y ← powQ bq q
            divQ 1 y
        else if (eqN q 0).val then pure 1 else pure 0).time) ≤ 2 * B ^ 12 := by omega
    exact htot.trans (mul_pow_le hB2 (show 2 ≤ 2 ^ 1 by norm_num))

/-- Unified `reqLawM` time bound under a single base `B ≥ 2` dominating all parameters. -/
private theorem reqLawM_time_le_pow (P : DirectedProblem V d) (Bk Q : ℕ) (p : Option V) (c : V)
    (T : List V) {B : ℕ} (hB2 : 2 ≤ B) (hG : gT V d ≤ B) (hQ : Q ≤ B)
    (hE : (d + 2) ^ Q ≤ B) (hd : d + 2 ≤ B)
    (hsz : sizeQ ((d : ℚ) + 2) + sizeQ (Bk : ℚ) + sizeN d + sizeN Bk + 10 ≤ B)
    (hK : 2 * Nat.size (d + 2) + 2 * Nat.size (max Bk 1) + 8 ≤ B) :
    (reqLawM P Bk Q p c T).time ≤ B ^ 22 := by
  have hB1 : 1 ≤ B := by omega
  set Dg := (max Bk 1) ^ Q
  set Btop := (Q + 1) * ((d + 2) ^ Q * (1 + Q * (d + 2) ^ Q))
  have hDg : 0 < Dg := pow_pos (by omega) Q
  have hgsz_top : gsz Dg Btop ≤ 2 * B ^ 2 := by
    have h0 := gsz_req_le d Bk Q
    have h1 : (Q + 1) * (2 * Nat.size (d + 2) + 2 * Nat.size (max Bk 1) + 8) ≤ (B + 1) * B :=
      Nat.mul_le_mul (by omega) hK
    nlinarith only [h0, h1, hB2]
  obtain ⟨hrm_grid, hsM, hrm_time⟩ := reqMassM_bounds_pow d Bk Q hB2 hQ hsz hK
  set M := (reqMassM d Bk Q).val
  have hlab_grid : ∀ q ≤ Q, OnGrid Dg (1 + Q * (d + 2) ^ Q) (reqLabLawM Bk M q).val :=
    fun q hq => (reqLabLawM_bounds_pow d Bk Q hB2 hQ hq hsz hrm_grid hsM).1
  have hlab_time : ∀ q ≤ Q, (reqLabLawM Bk M q).time ≤ B ^ 13 :=
    fun q hq => (reqLabLawM_bounds_pow d Bk Q hB2 hQ hq hsz hrm_grid hsM).2
  unfold reqLawM
  simp only [time_bind, addN, time_charge, val_charge, mapL_val, val_pure, List.map_id']
  let outer : Fin (Q + 1) → TimeM ℚ := fun q => do
    let S ← strLM d q.val
    sumL (fun σ => do
      let a ← reqAddrM P p c q.val σ
      let e ← listEqM d a T
      if e then reqLabLawM Bk M q.val else pure 0) S
  have houter_grid : ∀ q ∈ List.finRange (Q + 1),
      OnGrid Dg ((d + 2) ^ Q * (1 + Q * (d + 2) ^ Q)) (outer q).val := by
    intro q _
    have hqQ : q.val ≤ Q := by omega
    have hSlen : (strLM d q.val).val.length ≤ (d + 2) ^ Q := by
      rw [(strLM_bounds d q.val).1]; exact Nat.pow_le_pow_right (by omega) hqQ
    have hval : (outer q).val = ((strLM d q.val).val.map fun σ =>
        (do let a ← reqAddrM P p c q.val σ; let e ← listEqM d a T
            if e then reqLabLawM Bk M q.val else pure 0).val).sum := by
      simp [outer]
    rw [hval]
    have hls := OnGrid.list_sum (D := Dg) (B := 1 + Q * (d + 2) ^ Q)
      (l := (strLM d q.val).val.map fun σ =>
        (do let a ← reqAddrM P p c q.val σ; let e ← listEqM d a T
            if e then reqLabLawM Bk M q.val else pure 0).val)
      (fun x hx => by
        obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hx
        simp only [val_bind]
        split_ifs
        · exact hlab_grid q.val hqQ
        · exact OnGrid.zero.mono (Nat.zero_le _))
    rw [List.length_map] at hls
    exact hls.mono (Nat.mul_le_mul_right _ hSlen)
  have houter_time : ∀ q ∈ List.finRange (Q + 1), (outer q).time ≤ B ^ 17 := by
    intro q _
    have hqQ : q.val ≤ Q := by omega
    obtain ⟨hSlen, hSmem, hSt⟩ := strLM_bounds d q.val
    have hSpow : (d + 2) ^ q.val ≤ B := (Nat.pow_le_pow_right (by omega) hqQ).trans hE
    let inner : List (Fin (d + 2)) → TimeM ℚ := fun σ => do
      let a ← reqAddrM P p c q.val σ
      let e ← listEqM d a T
      if e then reqLabLawM Bk M q.val else pure 0
    have hin_g : ∀ σ ∈ (strLM d q.val).val, OnGrid Dg (1 + Q * (d + 2) ^ Q) (inner σ).val := by
      intro σ _
      simp only [inner, val_bind]
      split_ifs
      · exact hlab_grid q.val hqQ
      · exact OnGrid.zero.mono (Nat.zero_le _)
    have hin_t : ∀ σ ∈ (strLM d q.val).val, (inner σ).time ≤ B ^ 14 := by
      intro σ hσ
      have hσlen : σ.length = q.val := hSmem σ hσ
      obtain ⟨ha_t, ha_l⟩ := reqAddrM_bounds P p c q.val σ
      rw [hσlen] at ha_t ha_l
      simp only [inner, time_bind]
      have ha_t2 : (reqAddrM P p c q.val σ).time ≤ 11 * B ^ 3 := by
        have h1 : (2 * d + 4) * gT V d + 7 * d + 11 ≤ 10 * B ^ 2 := by nlinarith only [hd, hG, hB2]
        have h2 : q.val * ((2 * d + 4) * gT V d + 7 * d + 11) ≤ 10 * B ^ 3 := by
          calc _ ≤ B * (10 * B ^ 2) := Nat.mul_le_mul (by omega) h1
            _ = 10 * B ^ 3 := by ring
        have hB23 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by omega)
        have hB2b : 2 * B ≤ B ^ 2 := by nlinarith only [hB2]
        have hq1 : q.val + 1 ≤ B ^ 3 := by omega
        omega
      have he_t : (listEqM d (reqAddrM P p c q.val σ).val T).time ≤ 4 * B ^ 2 := by
        refine (listEqM_time_le d _ T).trans ?_
        have hlen2 : (reqAddrM P p c q.val σ).val.length ≤ 2 * B := by omega
        nlinarith only [hlen2, hG, hB2]
      have hbr_t : (if (listEqM d (reqAddrM P p c q.val σ).val T).val then reqLabLawM Bk M q.val
          else pure 0).time ≤ B ^ 13 := by
        split_ifs
        · exact hlab_time q.val hqQ
        · simp
      have h15 : 11 * B ^ 3 + 4 * B ^ 2 ≤ B ^ 13 := by
        have : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by omega)
        have : 11 * B ^ 3 + 4 * B ^ 2 ≤ 15 * B ^ 3 := by omega
        exact this.trans ((mul_pow_le hB2 (show 15 ≤ 2 ^ 4 by norm_num)).trans
          (Nat.pow_le_pow_right hB1 (by omega)))
      have htot : (reqAddrM P p c q.val σ).time +
          ((listEqM d (reqAddrM P p c q.val σ).val T).time +
            (if (listEqM d (reqAddrM P p c q.val σ).val T).val then reqLabLawM Bk M q.val
              else pure 0).time) ≤ 2 * B ^ 13 := by omega
      exact htot.trans (mul_pow_le hB2 (show 2 ≤ 2 ^ 1 by norm_num))
    have hsum := sumL_time_grid inner (strLM d q.val).val hDg hin_t hin_g
    rw [hSlen] at hsum
    have hBtop_in : (d + 2) ^ q.val * (1 + Q * (d + 2) ^ Q) ≤ Btop := by
      dsimp [Btop]
      have h1 : (d + 2) ^ q.val ≤ (d + 2) ^ Q := Nat.pow_le_pow_right (by omega) hqQ
      have h2 := Nat.mul_le_mul_right (1 + Q * (d + 2) ^ Q) h1
      exact h2.trans (Nat.le_mul_of_pos_left _ (by omega))
    have hgsz_in : (2 * gsz Dg ((d + 2) ^ q.val * (1 + Q * (d + 2) ^ Q)) + 1) ^ 2 ≤ 25 * B ^ 4 := by
      have h1 : gsz Dg ((d + 2) ^ q.val * (1 + Q * (d + 2) ^ Q)) ≤ 2 * B ^ 2 :=
        (gsz_mono le_rfl hBtop_in).trans hgsz_top
      calc _ ≤ (5 * B ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith only [h1, hB2]) 2
        _ = 25 * B ^ 4 := by ring
    have h25 : 25 * B ^ 4 ≤ B ^ 14 :=
      (mul_pow_le hB2 (show 25 ≤ 2 ^ 5 by norm_num)).trans (Nat.pow_le_pow_right hB1 (by omega))
    have hsum2 : (sumL inner (strLM d q.val).val).time ≤ 2 * B ^ 15 := by
      calc (sumL inner (strLM d q.val).val).time
          ≤ (d + 2) ^ q.val * (B ^ 14 + 25 * B ^ 4) :=
            hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hgsz_in _))
        _ ≤ B * (2 * B ^ 14) := Nat.mul_le_mul hSpow (by omega)
        _ = 2 * B ^ 15 := by ring
    have hSt2 : (strLM d q.val).time ≤ B ^ 15 := by
      have : (strLM d q.val).time ≤ 5 * B ^ 2 := by
        calc (strLM d q.val).time ≤ 5 * q.val * (d + 2) ^ q.val := hSt
          _ ≤ 5 * B * B := Nat.mul_le_mul (Nat.mul_le_mul_left 5 (by omega)) hSpow
          _ = 5 * B ^ 2 := by ring
      exact this.trans ((mul_pow_le hB2 (show 5 ≤ 2 ^ 3 by norm_num)).trans
        (Nat.pow_le_pow_right hB1 (by omega)))
    have htot : (outer q).time ≤ 3 * B ^ 15 := by
      show (strLM d q.val).time + (sumL inner (strLM d q.val).val).time ≤ 3 * B ^ 15
      omega
    exact htot.trans (mul_pow_le hB2 (show 3 ≤ 2 ^ 2 by norm_num))
  have hout_sum := sumL_time_grid outer (List.finRange (Q + 1)) hDg houter_time houter_grid
  rw [List.length_finRange] at hout_sum
  have hgsz_out : (2 * gsz Dg Btop + 1) ^ 2 ≤ 25 * B ^ 4 := by
    calc _ ≤ (5 * B ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith only [hgsz_top, hB2]) 2
      _ = 25 * B ^ 4 := by ring
  have h25 : 25 * B ^ 4 ≤ B ^ 17 :=
    (mul_pow_le hB2 (show 25 ≤ 2 ^ 5 by norm_num)).trans (Nat.pow_le_pow_right hB1 (by omega))
  have hout2 : (sumL outer (List.finRange (Q + 1))).time ≤ 4 * B ^ 18 := by
    calc (sumL outer (List.finRange (Q + 1))).time
        ≤ (Q + 1) * (B ^ 17 + 25 * B ^ 4) :=
          hout_sum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hgsz_out _))
      _ ≤ (2 * B) * (2 * B ^ 17) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * B ^ 18 := by ring
  have hmap_t : (mapL (fun q : Fin (Q + 1) => (pure q : TimeM (Fin (Q + 1))))
      (List.finRange (Q + 1))).time = Q + 2 := by rw [mapL_time]; simp
  have hQ1 : sizeN Q + sizeN 1 + 1 ≤ 2 * B := by
    simp only [sizeN, size_one]; have := size_le_self Q; omega
  have h15 : B ^ 15 ≤ B ^ 18 := Nat.pow_le_pow_right hB1 (by omega)
  have h4B : 2 * B + (Q + 2) ≤ B ^ 18 := by
    have h4b : 2 * B + (Q + 2) ≤ 4 * B ^ 1 := by rw [pow_one]; omega
    exact h4b.trans ((mul_pow_le hB2 (show 4 ≤ 2 ^ 2 by norm_num)).trans
      (Nat.pow_le_pow_right hB1 (by omega)))
  have htot : (reqMassM d Bk Q).time +
      (sizeN Q + sizeN 1 + 1 +
        ((mapL (fun q : Fin (Q + 1) => (pure q : TimeM (Fin (Q + 1))))
          (List.finRange (Q + 1))).time +
          (sumL outer (List.finRange (Q + 1))).time)) ≤ 6 * B ^ 18 := by
    rw [hmap_t]; omega
  exact htot.trans ((mul_pow_le hB2 (show 6 ≤ 2 ^ 3 by norm_num)).trans
    (Nat.pow_le_pow_right hB1 (by omega)))

end GridLaws

/-! ## 5. Polynomial-in-`Z` absorption and bounded `tabLawM` time theorems -/

section MainBound

variable {d : ℕ}

/-- The unified bound base `Z = (|V| + n + sizeQ q + 2) · (d + 2) ^ kOf tp n q`. -/
private def Zb (d : ℕ) (tp : TabParams) (V : Type) [Fintype V] (n : ℕ) (q : ℚ) : ℕ :=
  (Fintype.card V + n + sizeQ q + 2) * (d + 2) ^ kOf tp n q

private theorem two_le_Zb (d : ℕ) (tp : TabParams) (V : Type) [Fintype V] (n : ℕ) (q : ℚ) :
    2 ≤ Zb d tp V n q := by
  unfold Zb
  have h1 : 1 ≤ (d + 2) ^ kOf tp n q := Nat.one_le_pow _ _ (by omega)
  nlinarith

private theorem Y_le_Zb (d : ℕ) (tp : TabParams) (V : Type) [Fintype V] (n : ℕ) (q : ℚ) :
    Fintype.card V + n + sizeQ q + 2 ≤ Zb d tp V n q := by
  unfold Zb
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))

private theorem exp_le_Zb (d : ℕ) (tp : TabParams) (V : Type) [Fintype V] (n : ℕ) (q : ℚ) :
    (d + 2) ^ kOf tp n q ≤ Zb d tp V n q := by
  unfold Zb
  exact Nat.le_mul_of_pos_left _ (by omega)

private theorem gT_le_Zb (d : ℕ) (tp : TabParams) (V : Type) [Fintype V] (n : ℕ) (q : ℚ) :
    gT V d ≤ (Zb d tp V n q) ^ (2 * d + 6) :=
  KEnum2.N.gT_le_pow V d (Zb d tp V n q) (le_trans (by omega) (Y_le_Zb d tp V n q))

private theorem Zb_pow_eq (d : ℕ) (tp : TabParams) (V : Type) [Fintype V] (n : ℕ) (q : ℚ) (C : ℕ) :
    (Zb d tp V n q) ^ C =
      (Fintype.card V + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * kOf tp n q) := by
  unfold Zb
  rw [mul_pow, ← pow_mul, mul_comm (kOf tp n q) C]

private theorem kOfM_bounds (tp : TabParams) (n : ℕ) (q : ℚ) :
    (kOfM tp n q).val = kOf tp n q ∧
      kOf tp n q ≤ tp.X * (3 * (n + sizeQ q + 2) + 15) + tp.Cv ∧
      (kOfM tp n q).time ≤
        (n + sizeQ q + 2) + (n + sizeQ q + 6) ^ 2 + (n + sizeQ q + 9) ^ 2 +
        2 * (3 * (n + sizeQ q + 2) + 14) ^ 2 + (3 * (n + sizeQ q + 2) + 15) ^ 2 +
        (3 * (n + sizeQ q + 2) + 16) + (tp.X + 3 * (n + sizeQ q + 2) + 16) ^ 2 +
        (tp.X + 3 * (n + sizeQ q + 2) + 16 + tp.Cv) := by
  set S := n + sizeQ q + 2
  have hnS : Nat.size n ≤ n := size_le_self n
  have hsnq : sizeQ (n : ℚ) ≤ S := by rw [sizeQ_natCast]; omega
  have hsa : sizeQ (2 * (n : ℚ)) ≤ S + 3 := by
    have := sizeQ_mul_le 2 (n : ℚ); rw [sizeQ_two] at this; omega
  have hsb : sizeQ (2 * (n : ℚ) + 2) ≤ 2 * S + 13 := by
    have := sizeQ_add_le (2 * (n : ℚ)) 2; rw [sizeQ_two] at this; omega
  have hsr : sizeQ ((2 * (n : ℚ) + 2) / q) ≤ 3 * S + 13 := by
    have := sizeQ_div_le (2 * (n : ℚ) + 2) q; omega
  have hsm : Nat.size ⌈(2 * (n : ℚ) + 2) / q⌉₊ ≤ 3 * S + 14 :=
    (size_ceil_le _).trans (by omega)
  have hl : Nat.clog 2 ⌈(2 * (n : ℚ) + 2) / q⌉₊ ≤ 3 * S + 14 :=
    (clog_le_size _).trans hsm
  have hsl : Nat.size (Nat.clog 2 ⌈(2 * (n : ℚ) + 2) / q⌉₊) ≤ 3 * S + 14 :=
    (size_le_self _).trans hl
  have hsl1 : Nat.size (Nat.clog 2 ⌈(2 * (n : ℚ) + 2) / q⌉₊ + 1) ≤ 3 * S + 15 :=
    (size_le_self _).trans (by omega)
  have hsxl : Nat.size (tp.X * (Nat.clog 2 ⌈(2 * (n : ℚ) + 2) / q⌉₊ + 1)) ≤
      tp.X + 3 * S + 15 := by
    have := size_mul_le tp.X (Nat.clog 2 ⌈(2 * (n : ℚ) + 2) / q⌉₊ + 1)
    have := size_le_self tp.X; omega
  refine ⟨by simp [kOfM, kOf, castQ, mulQ, addQ, divQ, ceilQ, clog2, addN, mulN], ?_, ?_⟩
  · unfold kOf; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  · simp only [kOfM, castQ, mulQ, addQ, divQ, ceilQ, clog2, addN, mulN, time_bind,
      time_charge, val_charge, sizeN, sizeQ_two, size_one]
    have t1 : Nat.size n + 1 ≤ S := by omega
    have t2 : (3 + sizeQ (n : ℚ) + 1) ^ 2 ≤ (S + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have t3 : (sizeQ (2 * (n : ℚ)) + 3 + 1) ^ 2 ≤ (S + 7) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have t4 : (sizeQ (2 * (n : ℚ) + 2) + sizeQ q + 1) ^ 2 ≤ (3 * S + 14) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have t5 : (sizeQ ((2 * (n : ℚ) + 2) / q) + 1) ^ 2 ≤ (3 * S + 14) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have t6 : (Nat.size ⌈(2 * (n : ℚ) + 2) / q⌉₊ + 1) ^ 2 ≤ (3 * S + 15) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have t7 : Nat.size (Nat.clog 2 ⌈(2 * (n : ℚ) + 2) / q⌉₊) + 1 + 1 ≤ 3 * S + 16 := by omega
    have t8 : (Nat.size tp.X + Nat.size (Nat.clog 2 ⌈(2 * (n : ℚ) + 2) / q⌉₊ + 1) + 1) ^ 2 ≤
        (tp.X + 3 * S + 16) ^ 2 := by
      refine Nat.pow_le_pow_left ?_ 2; have := size_le_self tp.X; omega
    have t9 : Nat.size (tp.X * (Nat.clog 2 ⌈(2 * (n : ℚ) + 2) / q⌉₊ + 1)) +
        Nat.size tp.Cv + 1 ≤ tp.X + 3 * S + 16 + tp.Cv := by
      have := size_le_self tp.Cv; omega
    have e1 : S + 4 = n + sizeQ q + 6 := by omega
    have e2 : S + 7 = n + sizeQ q + 9 := by omega
    rw [e1] at t2; rw [e2] at t3
    omega

private theorem kOf_and_time_le_Zb (d : ℕ) (tp : TabParams) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] (n : ℕ) (q : ℚ),
      kOf tp n q ≤ (Zb d tp V n q) ^ C ∧ (kOfM tp n q).time ≤ (Zb d tp V n q) ^ C := by
  let K := tp.X + tp.Cv + 30
  refine ⟨2 * K + 16, fun V _ n q => ?_⟩
  set Z := Zb d tp V n q
  have hZ2 : 2 ≤ Z := two_le_Zb d tp V n q
  have hZ1 : 1 ≤ Z := by omega
  have hSZ : n + sizeQ q + 2 ≤ Z := le_trans (by omega) (Y_le_Zb d tp V n q)
  have hKZ : K ≤ Z ^ K := KEnum2.N.le_pow_self hZ2 K
  have h10 : 10 ≤ Z ^ 4 := by
    calc 10 ≤ 2 ^ 4 := by norm_num
      _ ≤ Z ^ 4 := Nat.pow_le_pow_left hZ2 4
  have h20 : 20 ≤ Z ^ 5 := by
    calc 20 ≤ 2 ^ 5 := by norm_num
      _ ≤ Z ^ 5 := Nat.pow_le_pow_left hZ2 5
  obtain ⟨_, hk, ht⟩ := kOfM_bounds tp n q
  have hX : tp.X ≤ K := by dsimp [K]; omega
  have hCv : tp.Cv ≤ K := by dsimp [K]; omega
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  have hM : tp.X + 3 * (n + sizeQ q + 2) + 16 + tp.Cv ≤ 20 * K * Z := by
    nlinarith only [hX, hCv, hSZ, hZ2, hK1]
  have hMZ : 20 * K * Z ≤ Z ^ (K + 6) := by
    calc 20 * K * Z ≤ Z ^ 5 * Z ^ K * Z ^ 1 := by
          rw [pow_one]; exact Nat.mul_le_mul (Nat.mul_le_mul h20 hKZ) le_rfl
      _ = Z ^ (K + 6) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hMle : tp.X + 3 * (n + sizeQ q + 2) + 16 + tp.Cv ≤ Z ^ (K + 6) := hM.trans hMZ
  constructor
  · have hkl : kOf tp n q ≤ 20 * K * Z := by
      nlinarith only [hk, hX, hCv, hSZ, hZ2, hK1]
    exact (hkl.trans hMZ).trans (Nat.pow_le_pow_right hZ1 (by omega))
  · have ht2 : (kOfM tp n q).time ≤ 10 * (tp.X + 3 * (n + sizeQ q + 2) + 16 + tp.Cv) ^ 2 := by
      set M := tp.X + 3 * (n + sizeQ q + 2) + 16 + tp.Cv
      have h1M : 1 ≤ M := by omega
      have hMsq : M ≤ M ^ 2 := by nlinarith only [h1M]
      have a1 : n + sizeQ q + 2 ≤ M := by omega
      have a2 : n + sizeQ q + 6 ≤ M := by omega
      have a3 : n + sizeQ q + 9 ≤ M := by omega
      have a4 : 3 * (n + sizeQ q + 2) + 14 ≤ M := by omega
      have a5 : 3 * (n + sizeQ q + 2) + 15 ≤ M := by omega
      have a6 : 3 * (n + sizeQ q + 2) + 16 ≤ M := by omega
      have a7 : tp.X + 3 * (n + sizeQ q + 2) + 16 ≤ M := by omega
      have p2 := Nat.pow_le_pow_left a2 2
      have p3 := Nat.pow_le_pow_left a3 2
      have p4 := Nat.pow_le_pow_left a4 2
      have p5 := Nat.pow_le_pow_left a5 2
      have p7 := Nat.pow_le_pow_left a7 2
      omega
    calc (kOfM tp n q).time ≤ 10 * (Z ^ (K + 6)) ^ 2 :=
          ht2.trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hMle 2))
      _ ≤ Z ^ 4 * Z ^ (2 * K + 12) := by
          rw [← pow_mul]
          refine Nat.mul_le_mul h10 (Nat.pow_le_pow_right hZ1 (by omega))
      _ = Z ^ (2 * K + 16) := by rw [← pow_add]; congr 1; ring

private theorem ballLawM_time_le_Zb (d : ℕ) (tp : TabParams) (r : ℕ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (q : ℚ)
      (p : Option V) (c : V) (T : List V),
      (ballLawM P r p c T).time ≤ (Zb d tp V n q) ^ C := by
  let A := max (2 * d + 6) (max ((d + 2) ^ r) (max r (d + 10))) + 1
  refine ⟨11 * A, fun V _ _ P n q p c T => ?_⟩
  set Z := Zb d tp V n q
  set B := Z ^ A
  have hZ2 : 2 ≤ Z := two_le_Zb d tp V n q
  have hZ1 : 1 ≤ Z := by omega
  have hB2 : 2 ≤ B := hZ2.trans (by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ A := Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hG : gT V d ≤ B :=
    (gT_le_Zb d tp V n q).trans (Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hdr : (d + 2) ^ r ≤ B :=
    (KEnum2.N.le_pow_self hZ2 _).trans (Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hr : r ≤ B :=
    (KEnum2.N.le_pow_self hZ2 _).trans (Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hd : d + 10 ≤ B :=
    (KEnum2.N.le_pow_self hZ2 _).trans (Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have ht := ballLawM_time_le P r p c T
  have h1 : ((d + 2) ^ r + 1) ^ 2 ≤ 4 * B ^ 2 := by
    calc _ ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * B ^ 2 := by ring
  have h2 : (2 * d + 5) * gT V d + d + 10 ≤ 3 * B ^ 2 := by nlinarith only [hd, hG, hB2]
  have h3 : (gT V d + 3) ^ 2 ≤ 9 * B ^ 2 := by
    calc _ ≤ (3 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 9 * B ^ 2 := by ring
  have h4 : ((d + 2) ^ r + 1) ^ 2 * ((2 * d + 5) * gT V d + d + 10) ≤ 12 * B ^ 4 := by
    calc _ ≤ (4 * B ^ 2) * (3 * B ^ 2) := Nat.mul_le_mul h1 h2
      _ = 12 * B ^ 4 := by ring
  have h5 : r * (((d + 2) ^ r + 1) ^ 2 * ((2 * d + 5) * gT V d + d + 10) + (gT V d + 3) ^ 2) ≤
      21 * B ^ 5 := by
    have : 9 * B ^ 2 ≤ 9 * B ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by omega) (by omega))
    calc _ ≤ B * (21 * B ^ 4) := Nat.mul_le_mul hr (by omega)
      _ = 21 * B ^ 5 := by ring
  have h6 : ((d + 2) ^ r + 1) ^ 2 * (gT V d + 2) ≤ 8 * B ^ 3 := by
    calc _ ≤ (4 * B ^ 2) * (2 * B) := Nat.mul_le_mul h1 (by omega)
      _ = 8 * B ^ 3 := by ring
  have h7 : (d + 2) ^ r * (gT V d + 2) ≤ 2 * B ^ 2 := by nlinarith only [hdr, hG, hB2]
  have hB15 : B ≤ B ^ 5 := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hB25 : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hB35 : B ^ 3 ≤ B ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have htot : (ballLawM P r p c T).time ≤ 34 * B ^ 5 := by
    have : gT V d + ((d + 2) ^ r + 1) ≤ 3 * B := by omega
    omega
  have h11 : 34 * B ^ 5 ≤ B ^ 11 := mul_pow_le hB2 (show 34 ≤ 2 ^ 6 by decide)
  calc (ballLawM P r p c T).time ≤ B ^ 11 := htot.trans h11
    _ = Z ^ (11 * A) := by dsimp [B]; rw [← pow_mul, mul_comm]

private theorem readLawM_time_le_Zb (d : ℕ) (tp : TabParams) (J : ℕ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (q : ℚ)
      (j : ℕ), j ≤ J → ∀ (p : Option V) (c : V) (ℓ : Letter d) (T : List V),
      (readLawM P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁ j p c ℓ T).time ≤
        (Zb d tp V n q) ^ C := by
  obtain ⟨Ck, hCk⟩ := kOf_and_time_le_Zb d tp
  obtain ⟨Cb, hCb⟩ := ballLawM_time_le_Zb d tp tp.r₁
  let cRevSz := sizeQ tp.κ + sizeQ tp.c + sizeN d + 10
  let cRevK := Nat.size (d + 1) + Nat.size tp.c.num.natAbs + Nat.size (tp.κ.num.natAbs + 1) +
    2 * Nat.size tp.c.den + 2 * Nat.size (tp.κ.den * max d 1) + 5
  let cReqSz := sizeQ ((d : ℚ) + 2) + sizeQ (tp.B : ℚ) + sizeN d + sizeN tp.B + 10
  let cReqK := 2 * Nat.size (d + 2) + 2 * Nat.size (max tp.B 1) + 8
  let A := max (2 * d + 6) (max (tp.CH + Ck) (max (tp.CQ + Ck)
    (max (d + 2) (max cRevSz (max cRevK (max cReqSz cReqK)))))) + 1
  let C1 := max (22 * A) Cb
  let C2 := max C1 (4 * J + 2 * d + 40) + 2
  refine ⟨C2, fun V _ _ P n q j hj p c ℓ T => ?_⟩
  set Z := Zb d tp V n q
  set B := Z ^ A
  have hZ2 : 2 ≤ Z := two_le_Zb d tp V n q
  have hZ1 : 1 ≤ Z := by omega
  have hB2 : 2 ≤ B := hZ2.trans (by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ A := Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hk := (hCk V n q).1
  have hG : gT V d ≤ B :=
    (gT_le_Zb d tp V n q).trans (Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hH : tp.CH * kOf tp n q ≤ B := by
    have h1 : tp.CH * kOf tp n q ≤ Z ^ tp.CH * Z ^ Ck :=
      Nat.mul_le_mul (KEnum2.N.le_pow_self hZ2 tp.CH) hk
    rw [← pow_add] at h1
    exact h1.trans (Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hQ : tp.CQ * kOf tp n q ≤ B := by
    have h1 : tp.CQ * kOf tp n q ≤ Z ^ tp.CQ * Z ^ Ck :=
      Nat.mul_le_mul (KEnum2.N.le_pow_self hZ2 tp.CQ) hk
    rw [← pow_add] at h1
    exact h1.trans (Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hEH : (d + 1) ^ (tp.CH * kOf tp n q) ≤ B := by
    have h1 : (d + 1) ^ (tp.CH * kOf tp n q) ≤ (d + 2) ^ (tp.CH * kOf tp n q) :=
      Nat.pow_le_pow_left (by omega) _
    have h2 : (d + 2) ^ (tp.CH * kOf tp n q) = ((d + 2) ^ kOf tp n q) ^ tp.CH := by
      rw [← pow_mul, mul_comm]
    have h3 : ((d + 2) ^ kOf tp n q) ^ tp.CH ≤ Z ^ tp.CH :=
      Nat.pow_le_pow_left (exp_le_Zb d tp V n q) tp.CH
    exact (h1.trans (h2 ▸ h3)).trans (Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hEQ : (d + 2) ^ (tp.CQ * kOf tp n q) ≤ B := by
    have h2 : (d + 2) ^ (tp.CQ * kOf tp n q) = ((d + 2) ^ kOf tp n q) ^ tp.CQ := by
      rw [← pow_mul, mul_comm]
    have h3 : ((d + 2) ^ kOf tp n q) ^ tp.CQ ≤ Z ^ tp.CQ :=
      Nat.pow_le_pow_left (exp_le_Zb d tp V n q) tp.CQ
    exact (h2 ▸ h3).trans (Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hd : d + 2 ≤ B :=
    (KEnum2.N.le_pow_self hZ2 _).trans (Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hRevSz : cRevSz ≤ B :=
    (KEnum2.N.le_pow_self hZ2 _).trans (Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hRevK : cRevK ≤ B :=
    (KEnum2.N.le_pow_self hZ2 _).trans (Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hReqSz : cReqSz ≤ B :=
    (KEnum2.N.le_pow_self hZ2 _).trans (Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hReqK : cReqK ≤ B :=
    (KEnum2.N.le_pow_self hZ2 _).trans (Nat.pow_le_pow_right hZ1 (by dsimp [A]; omega))
  have hB22 : B ^ 22 ≤ Z ^ C1 := by
    have e : B ^ 22 = Z ^ (22 * A) := by dsimp [B]; rw [← pow_mul, mul_comm]
    rw [e]; exact Nat.pow_le_pow_right hZ1 (le_max_left _ _)
  have hbase : ∀ (j' : ℕ) (p' : Option V) (c' : V), j' ≤ J →
      (baseLawM P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁ j' p' c' T).time ≤
        2 * J + 10 + Z ^ C1 := by
    intro j' p' c' hj'
    unfold baseLawM
    simp only [time_bind, eqN_time, sizeN, Nat.size_zero]
    have hsj : Nat.size j' ≤ J := (size_le_self j').trans hj'
    have h5 : Nat.size 5 = 3 := by decide
    have hbr : (if (eqN j' 0).val then revLawM P (tp.CH * kOf tp n q) tp.κ tp.c p' c' T
        else if (eqN j' 5).val then ballLawM P tp.r₁ p' c' T
        else reqLawM P tp.B (tp.CQ * kOf tp n q) p' c' T).time ≤ Z ^ C1 := by
      split_ifs
      · exact (revLawM_time_le_pow P _ tp.κ tp.c p' c' T hB2 hG hH hEH hd hRevSz hRevK).trans hB22
      · exact (hCb V P n q p' c' T).trans (Nat.pow_le_pow_right hZ1 (le_max_right _ _))
      · exact (reqLawM_time_le_pow P tp.B _ p' c' T hB2 hG hQ hEQ hd hReqSz hReqK).trans hB22
    omega
  unfold readLawM
  simp only [time_bind, ltN_time, sizeN]
  have hsj : Nat.size j ≤ J := (size_le_self j).trans hj
  have h6 : Nat.size 6 = 3 := by decide
  have hbr : (if (ltN j 6).val then
        baseLawM P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁ j p c T
      else do
        let j' ← subN j 6
        let o ← targetM P p c ℓ
        match o with
        | some x =>
            baseLawM P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁ j' (some c) x T
        | none => nilLawM d T).time ≤
      3 * J + 14 + 3 * gT V d + Z ^ C1 := by
    split_ifs
    · have := hbase j p c hj; omega
    · simp only [time_bind, subN, time_charge, val_charge, sizeN]
      have ht := targetM_time_le P p c ℓ
      cases (targetM P p c ℓ).val with
      | none => dsimp only; rw [nilLawM_time]; omega
      | some x =>
        dsimp only
        have := hbase (j - 6) (some c) x (by omega)
        omega
  have hg3 : 3 * gT V d ≤ Z ^ (2 * d + 8) := by
    have h3 : 3 ≤ Z ^ 2 := by
      calc 3 ≤ 2 ^ 2 := by norm_num
        _ ≤ Z ^ 2 := Nat.pow_le_pow_left hZ2 2
    calc 3 * gT V d ≤ Z ^ 2 * Z ^ (2 * d + 6) := Nat.mul_le_mul h3 (gT_le_Zb d tp V n q)
      _ = Z ^ (2 * d + 8) := by rw [← pow_add]; congr 1; ring
  have hlin : 4 * J + 18 ≤ Z ^ (4 * J + 2 * d + 40) :=
    (KEnum2.N.le_pow_self hZ2 _).trans (Nat.pow_le_pow_right hZ1 (by omega))
  have hg3' : 3 * gT V d ≤ Z ^ (4 * J + 2 * d + 40) :=
    hg3.trans (Nat.pow_le_pow_right hZ1 (by omega))
  have hC1 : Z ^ C1 ≤ Z ^ max C1 (4 * J + 2 * d + 40) :=
    Nat.pow_le_pow_right hZ1 (le_max_left _ _)
  have hC1' : Z ^ (4 * J + 2 * d + 40) ≤ Z ^ max C1 (4 * J + 2 * d + 40) :=
    Nat.pow_le_pow_right hZ1 (le_max_right _ _)
  have htot : Nat.size j + Nat.size 6 + 1 +
      (if (ltN j 6).val then
        baseLawM P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁ j p c T
      else do
        let j' ← subN j 6
        let o ← targetM P p c ℓ
        match o with
        | some x =>
            baseLawM P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁ j' (some c) x T
        | none => nilLawM d T).time ≤ 3 * Z ^ max C1 (4 * J + 2 * d + 40) := by
    omega
  exact htot.trans (mul_pow_le hZ2 (show 3 ≤ 2 ^ 2 by norm_num))

/-- General `tabLawM` time bound for arbitrary `i : ℕ`, isolating the `7 · sizeN i` cost of the
branch comparisons on `i` (`MSATabMirror.lean:391-414`). -/
theorem tabLawM_time_add_sizeN (tp : TabParams) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (q : ℚ)
      (i : ℕ) (p : Option V) (c : V) (ℓ : Letter d) (T : List V),
      (tabLawM tp P n q i p c ℓ T).time ≤
        (Fintype.card V + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * kOf tp n q) + 7 * sizeN i := by
  obtain ⟨Ck, hCk⟩ := kOf_and_time_le_Zb d tp
  obtain ⟨CbR, hCbR⟩ := ballLawM_time_le_Zb d tp (tp.R + 1)
  let nl := (KEnum.lettersQ d).length
  let nS := 12 * nl
  obtain ⟨Cr, hCr⟩ := readLawM_time_le_Zb d tp (12 + nS)
  -- Constant upper bound for all `d, tp`-only overhead in `tabLawM`
  let Cconst := (tp.R + 2) + (d.factorial * (d + 2) + 1) + (nl + 1) + (12 + nl + 1) ^ 2 +
    (nl + 1) + nl * (nl + 2 + (12 + nl + 1) ^ 2 + 24 * nl + 2) + 1 +
    (12 + nl + 1) ^ 2 + (24 * nl + 1) + nl + (nS + 40)
  let Cpre := max Ck (max (2 * (tp.CH + tp.CQ + Ck + 4)) (max (2 * d + 8) (max Cconst (max CbR Cr))))
  refine ⟨Cpre + 4, fun V _ _ P n q i p c ℓ T => ?_⟩
  rw [← Zb_pow_eq]
  set Z := Zb d tp V n q
  have hZ2 : 2 ≤ Z := two_le_Zb d tp V n q
  have hZ1 : 1 ≤ Z := by omega
  have hZpre : ∀ c ≤ Cconst, c ≤ Z ^ Cpre := fun c hc =>
    (KEnum2.N.le_pow_self hZ2 c).trans (Nat.pow_le_pow_right hZ1 (hc.trans (by dsimp [Cpre]; omega)))
  obtain ⟨hk_val, _, _⟩ := kOfM_bounds tp n q
  obtain ⟨hk_le, hk_t⟩ := hCk V n q
  have hLs_val : (KEnum.lettersQM d).val = KEnum.lettersQ d := KEnum.lettersQM_val d
  have hLs_t : (KEnum.lettersQM d).time = d.factorial * (d + 2) + 1 := KEnum.lettersQM_time d
  -- Prefix times before `ltN i 12`
  have hmulH : (mulN tp.CH (kOf tp n q)).time ≤ Z ^ (2 * (tp.CH + tp.CQ + Ck + 4)) := by
    simp only [mulN, time_charge, sizeN]
    have h1 : Nat.size tp.CH + Nat.size (kOf tp n q) + 1 ≤ Z ^ (tp.CH + Ck + 2) := by
      have ha : Nat.size tp.CH ≤ Z ^ tp.CH := (size_le_self _).trans (KEnum2.N.le_pow_self hZ2 _)
      have hb : Nat.size (kOf tp n q) ≤ Z ^ Ck := (size_le_self _).trans hk_le
      have h12 : Nat.size tp.CH + Nat.size (kOf tp n q) + 1 ≤ 3 * Z ^ (tp.CH + Ck) := by
        have h1a : Z ^ tp.CH ≤ Z ^ (tp.CH + Ck) := Nat.pow_le_pow_right hZ1 (by omega)
        have h1b : Z ^ Ck ≤ Z ^ (tp.CH + Ck) := Nat.pow_le_pow_right hZ1 (by omega)
        have h1c : 1 ≤ Z ^ (tp.CH + Ck) := Nat.one_le_pow _ _ hZ1
        omega
      exact h12.trans (mul_pow_le hZ2 (show 3 ≤ 2 ^ 2 by norm_num))
    calc (Nat.size tp.CH + Nat.size (kOf tp n q) + 1) ^ 2
        ≤ (Z ^ (tp.CH + Ck + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = Z ^ (2 * (tp.CH + Ck + 2)) := by rw [← pow_mul]; congr 1; ring
      _ ≤ Z ^ (2 * (tp.CH + tp.CQ + Ck + 4)) := Nat.pow_le_pow_right hZ1 (by omega)
  have hmulQ : (mulN tp.CQ (kOf tp n q)).time ≤ Z ^ (2 * (tp.CH + tp.CQ + Ck + 4)) := by
    simp only [mulN, time_charge, sizeN]
    have h1 : Nat.size tp.CQ + Nat.size (kOf tp n q) + 1 ≤ Z ^ (tp.CQ + Ck + 2) := by
      have ha : Nat.size tp.CQ ≤ Z ^ tp.CQ := (size_le_self _).trans (KEnum2.N.le_pow_self hZ2 _)
      have hb : Nat.size (kOf tp n q) ≤ Z ^ Ck := (size_le_self _).trans hk_le
      have h12 : Nat.size tp.CQ + Nat.size (kOf tp n q) + 1 ≤ 3 * Z ^ (tp.CQ + Ck) := by
        have h1a : Z ^ tp.CQ ≤ Z ^ (tp.CQ + Ck) := Nat.pow_le_pow_right hZ1 (by omega)
        have h1b : Z ^ Ck ≤ Z ^ (tp.CQ + Ck) := Nat.pow_le_pow_right hZ1 (by omega)
        have h1c : 1 ≤ Z ^ (tp.CQ + Ck) := Nat.one_le_pow _ _ hZ1
        omega
      exact h12.trans (mul_pow_le hZ2 (show 3 ≤ 2 ^ 2 by norm_num))
    calc (Nat.size tp.CQ + Nat.size (kOf tp n q) + 1) ^ 2
        ≤ (Z ^ (tp.CQ + Ck + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = Z ^ (2 * (tp.CQ + Ck + 2)) := by rw [← pow_mul]; congr 1; ring
      _ ≤ Z ^ (2 * (tp.CH + tp.CQ + Ck + 4)) := Nat.pow_le_pow_right hZ1 (by omega)
  have hR1 : (addN tp.R 1).time ≤ tp.R + 2 := by
    simp only [addN, time_charge, sizeN, size_one]; have := size_le_self tp.R; omega
  have hmulS : (mulN 12 nl).time ≤ (12 + nl + 1) ^ 2 := by
    simp only [mulN, time_charge, sizeN]
    refine Nat.pow_le_pow_left ?_ 2
    have := size_le_self 12; have := size_le_self nl; omega
  have h12 : Nat.size 12 = 4 := by decide
  have h0 : Nat.size 0 = 0 := by decide
  have h1 : Nat.size 1 = 1 := size_one
  have hnS_sz : Nat.size nS ≤ nS := size_le_self nS
  -- Size monotonicity for subtracted indices
  have hsi1 : sizeN (i - 12) ≤ sizeN i := size_mono (Nat.sub_le i 12)
  have hsi2 : sizeN (i - 12 - 1) ≤ sizeN i := size_mono (by omega)
  have hsi3 : sizeN (i - 12 - 1 - 12) ≤ sizeN i := size_mono (by omega)
  -- Bound the shift branch when `i3 < nS`
  have hshift : ∀ i3 < nS, (do
      let o ← targetM P p c ℓ
      match o with
      | some u => do
        let lams ← mapL (fun x : Fin nl => pure x) (List.finRange nl)
        let lam ← findL (fun x : Fin nl => do
          let x1 ← addN x.val 1
          let hi ← mulN 12 x1
          ltN i3 hi) lams
        match lam with
        | some x => do
          let lo ← mulN 12 x.val
          let j ← subN i3 lo
          let lt ← getL (KEnum.lettersQ d) x.val ℓ
          readLawM P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁ j (some c) u lt T
        | none => nilLawM d T
      | none => nilLawM d T).time ≤ 3 * Z ^ Cpre := by
    intro i3 hi3
    simp only [time_bind]
    have ht_tar : (targetM P p c ℓ).time ≤ Z ^ Cpre := by
      have h3 : 3 ≤ Z ^ 2 := by
        calc 3 ≤ 2 ^ 2 := by norm_num
          _ ≤ Z ^ 2 := Nat.pow_le_pow_left hZ2 2
      have h3g : 3 * gT V d ≤ Z ^ (2 * d + 8) := by
        calc 3 * gT V d ≤ Z ^ 2 * Z ^ (2 * d + 6) := Nat.mul_le_mul h3 (gT_le_Zb d tp V n q)
          _ = Z ^ (2 * d + 8) := by rw [← pow_add]; congr 1; ring
      exact ((targetM_time_le P p c ℓ).trans h3g).trans
        (Nat.pow_le_pow_right hZ1 (by dsimp [Cpre]; omega))
    cases (targetM P p c ℓ).val with
    | none => dsimp only; rw [nilLawM_time]; omega
    | some u =>
      dsimp only
      simp only [time_bind, mapL_val, val_pure, List.map_id']
      have hlams : (mapL (fun x : Fin nl => (pure x : TimeM (Fin nl))) (List.finRange nl)).time =
          nl + 1 := by rw [mapL_time]; simp
      have hfind : (findL (fun x : Fin nl => do
          let x1 ← addN x.val 1
          let hi ← mulN 12 x1
          ltN i3 hi) (List.finRange nl)).time ≤
          nl * (nl + 2 + (12 + nl + 1) ^ 2 + 24 * nl + 2) + 1 := by
        refine (findL_time_le _ (c := nl + 2 + (12 + nl + 1) ^ 2 + 24 * nl + 1) (fun x => ?_) _).trans
          (by simp)
        simp only [time_bind, addN, mulN, ltN_time, time_charge, val_charge, sizeN, size_one]
        have hx : x.val < nl := x.isLt
        have s1 : Nat.size x.val ≤ nl := (size_le_self _).trans (by omega)
        have s2 : Nat.size 12 ≤ 12 := size_le_self 12
        have s3 : Nat.size (x.val + 1) ≤ nl := (size_le_self _).trans (by omega)
        have s4 : (Nat.size 12 + Nat.size (x.val + 1) + 1) ^ 2 ≤ (12 + nl + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have s5 : Nat.size i3 ≤ 12 * nl := (size_le_self _).trans (by omega)
        have s6 : Nat.size (12 * (x.val + 1)) ≤ 12 * nl := (size_le_self _).trans (by omega)
        omega
      cases hlam : (findL (fun x : Fin nl => do
          let x1 ← addN x.val 1
          let hi ← mulN 12 x1
          ltN i3 hi) (List.finRange nl)).val with
      | none =>
        dsimp only
        rw [nilLawM_time, hlams]
        have hc := hZpre ((nl + 1) + (nl * (nl + 2 + (12 + nl + 1) ^ 2 + 24 * nl + 2) + 1))
          (by dsimp [Cconst]; omega)
        omega
      | some x =>
        dsimp only
        have hlo_v : (mulN 12 x.val).val = 12 * x.val := rfl
        have hj_v : (subN i3 (12 * x.val)).val = i3 - 12 * x.val := rfl
        have hget_v : (getL (KEnum.lettersQ d) x.val ℓ).val = (KEnum.lettersQ d).getD x.val ℓ := rfl
        simp only [time_bind, hlo_v, hj_v, hget_v]
        have hx : x.val < nl := x.isLt
        have hlo_t : (mulN 12 x.val).time ≤ (12 + nl + 1) ^ 2 := by
          simp only [mulN, time_charge, sizeN]
          refine Nat.pow_le_pow_left ?_ 2
          have := size_le_self 12; have := size_le_self x.val; omega
        have hj_t : (subN i3 (12 * x.val)).time ≤ 24 * nl + 1 := by
          simp only [subN, time_charge, sizeN]
          have := size_le_self i3; have := size_le_self (12 * x.val); omega
        have hget_t : (getL (KEnum.lettersQ d) x.val ℓ).time ≤ nl := by
          simp only [getL, time_charge]; omega
        have hread : (readLawM P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁
            (i3 - 12 * x.val) (some c) u ((KEnum.lettersQ d).getD x.val ℓ) T).time ≤ Z ^ Cpre :=
          (hCr V P n q (i3 - 12 * x.val) (by omega) (some c) u _ T).trans
            (Nat.pow_le_pow_right hZ1 (by dsimp [Cpre]; omega))
        have hc := hZpre ((nl + 1) + (nl * (nl + 2 + (12 + nl + 1) ^ 2 + 24 * nl + 2) + 1) +
          (12 + nl + 1) ^ 2 + (24 * nl + 1) + nl) (by dsimp [Cconst]; omega)
        rw [hlams]; omega
  -- Put everything together in `tabLawM`
  have hH_v : (mulN tp.CH (kOf tp n q)).val = tp.CH * kOf tp n q := rfl
  have hQ_v : (mulN tp.CQ (kOf tp n q)).val = tp.CQ * kOf tp n q := rfl
  have hR1_v : (addN tp.R 1).val = tp.R + 1 := rfl
  have hnl_v : (lengthL (KEnum.lettersQ d)).val = nl := rfl
  have hnl_t : (lengthL (KEnum.lettersQ d)).time = nl + 1 := rfl
  have hnS_v : (mulN 12 nl).val = nS := rfl
  unfold tabLawM
  simp only [time_bind, hk_val, hH_v, hQ_v, hR1_v, hLs_val, hLs_t, hnl_v, hnl_t, hnS_v, ltN_time,
    ltN_val]
  have hpre_sum : (kOfM tp n q).time +
      ((mulN tp.CH (kOf tp n q)).time +
        ((mulN tp.CQ (kOf tp n q)).time +
          ((addN tp.R 1).time +
            ((d.factorial * (d + 2) + 1) +
              ((nl + 1) + (mulN 12 nl).time))))) ≤ 4 * Z ^ Cpre := by
    have p1 : (kOfM tp n q).time ≤ Z ^ Cpre :=
      hk_t.trans (Nat.pow_le_pow_right hZ1 (by dsimp [Cpre]; omega))
    have p2 : (mulN tp.CH (kOf tp n q)).time ≤ Z ^ Cpre :=
      hmulH.trans (Nat.pow_le_pow_right hZ1 (by dsimp [Cpre]; omega))
    have p3 : (mulN tp.CQ (kOf tp n q)).time ≤ Z ^ Cpre :=
      hmulQ.trans (Nat.pow_le_pow_right hZ1 (by dsimp [Cpre]; omega))
    have p4 : (addN tp.R 1).time + ((d.factorial * (d + 2) + 1) +
        ((nl + 1) + (mulN 12 nl).time)) ≤ Z ^ Cpre :=
      hZpre _ (by dsimp [Cconst]; omega)
    omega
  have hbody : (sizeN i + sizeN 12 + 1) +
      (if decide (i < 12) = true then
        readLawM P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁ i p c ℓ T
      else do
        let i1 ← subN i 12
        let b2 ← eqN i1 0
        if b2 then ballLawM P (tp.R + 1) p c T
        else do
          let i2 ← subN i1 1
          let b3 ← ltN i2 12
          if b3 then
            readLawM P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁ i2 p c ℓ T
          else do
            let i3 ← subN i2 12
            let b4 ← ltN i3 nS
            if b4 then do
              let o ← targetM P p c ℓ
              match o with
              | some u => do
                let lams ← mapL (fun x : Fin nl => pure x) (List.finRange nl)
                let lam ← findL (fun x : Fin nl => do
                  let x1 ← addN x.val 1
                  let hi ← mulN 12 x1
                  ltN i3 hi) lams
                match lam with
                | some x => do
                  let lo ← mulN 12 x.val
                  let j ← subN i3 lo
                  let lt ← getL (KEnum.lettersQ d) x.val ℓ
                  readLawM P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁ j
                    (some c) u lt T
                | none => nilLawM d T
              | none => nilLawM d T
            else ballLawM P (tp.R + 1) p c T).time ≤ 4 * Z ^ Cpre + 7 * sizeN i := by
    have hc40 : nS + 40 ≤ Z ^ Cpre := hZpre _ (by dsimp [Cconst]; omega)
    have hs1_v : (subN i 12).val = i - 12 := rfl
    have hs1_t : (subN i 12).time = sizeN i + sizeN 12 + 1 := rfl
    have hs2_v : (subN (i - 12) 1).val = i - 12 - 1 := rfl
    have hs2_t : (subN (i - 12) 1).time = sizeN (i - 12) + sizeN 1 + 1 := rfl
    have hs3_v : (subN (i - 12 - 1) 12).val = i - 12 - 1 - 12 := rfl
    have hs3_t : (subN (i - 12 - 1) 12).time = sizeN (i - 12 - 1) + sizeN 12 + 1 := rfl
    by_cases h1lt : i < 12
    · simp only [h1lt, decide_true, ↓reduceIte]
      have hr : (readLawM P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁ i p c ℓ T).time ≤
          Z ^ Cpre := (hCr V P n q i (by omega) p c ℓ T).trans (Nat.pow_le_pow_right hZ1 (by dsimp [Cpre]; omega))
      simp only [sizeN] at *
      omega
    · simp only [h1lt, decide_false, Bool.false_eq_true, ↓reduceIte, time_bind, hs1_v, hs1_t,
        eqN_time, eqN_val]
      by_cases h2eq : i - 12 = 0
      · simp only [h2eq, decide_true, ↓reduceIte]
        have hb : (ballLawM P (tp.R + 1) p c T).time ≤ Z ^ Cpre :=
          (hCbR V P n q p c T).trans (Nat.pow_le_pow_right hZ1 (by dsimp [Cpre]; omega))
        simp only [sizeN] at *
        omega
      · simp only [h2eq, decide_false, Bool.false_eq_true, ↓reduceIte, time_bind, hs2_v, hs2_t,
          ltN_time, ltN_val]
        by_cases h3lt : i - 12 - 1 < 12
        · simp only [h3lt, decide_true, ↓reduceIte]
          have hr : (readLawM P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁
              (i - 12 - 1) p c ℓ T).time ≤ Z ^ Cpre :=
            (hCr V P n q (i - 12 - 1) (by omega) p c ℓ T).trans
              (Nat.pow_le_pow_right hZ1 (by dsimp [Cpre]; omega))
          simp only [sizeN] at *
          omega
        · simp only [h3lt, decide_false, Bool.false_eq_true, ↓reduceIte, time_bind, hs3_v, hs3_t,
            ltN_time, ltN_val]
          by_cases h4lt : i - 12 - 1 - 12 < nS
          · simp only [h4lt, decide_true, ↓reduceIte]
            have hsh := hshift (i - 12 - 1 - 12) h4lt
            simp only [sizeN] at *
            omega
          · simp only [h4lt, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hb : (ballLawM P (tp.R + 1) p c T).time ≤ Z ^ Cpre :=
              (hCbR V P n q p c T).trans (Nat.pow_le_pow_right hZ1 (by dsimp [Cpre]; omega))
            simp only [sizeN] at *
            omega
  have h8 : 8 * Z ^ Cpre ≤ Z ^ (Cpre + 4) :=
    (mul_pow_le hZ2 (show 8 ≤ 2 ^ 3 by decide)).trans (Nat.pow_le_pow_right hZ1 (by omega))
  have hcomb : ∀ {a₁ a₂ a₃ a₄ a₅ a₆ a₇ b : ℕ} {A B C : ℕ},
      a₁ + (a₂ + (a₃ + (a₄ + (a₅ + (a₆ + a₇))))) ≤ A → b ≤ B → A + B ≤ C →
      a₁ + (a₂ + (a₃ + (a₄ + (a₅ + (a₆ + (a₇ + b)))))) ≤ C := by intros; omega
  exact hcomb hpre_sum hbody (by omega)

/-- Corrected `tabLawM_time` for all valid trial indices `i < 27 + 12 * nL d` (`MSATabNodes.lean:162`). -/
theorem tabLawM_time_bounded (tp : TabParams) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (q : ℚ)
      (i : ℕ), i < 27 + 12 * nL d →
      ∀ (p : Option V) (c : V) (ℓ : Letter d) (T : List V),
      (tabLawM tp P n q i p c ℓ T).time ≤
        (Fintype.card V + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * kOf tp n q) := by
  obtain ⟨C, hC⟩ := tabLawM_time_add_sizeN (d := d) tp
  let K := 7 * (27 + 12 * nL d)
  refine ⟨max C K + 1, fun V _ _ P n q i hi p c ℓ T => ?_⟩
  rw [← Zb_pow_eq]
  have h1 := hC V P n q i p c ℓ T
  rw [← Zb_pow_eq] at h1
  have hZ2 : 2 ≤ Zb d tp V n q := two_le_Zb d tp V n q
  have h2 : 7 * sizeN i ≤ (Zb d tp V n q) ^ K := by
    have : 7 * sizeN i ≤ K := by have := size_le_self i; dsimp [K, sizeN]; omega
    exact this.trans (KEnum2.N.le_pow_self hZ2 K)
  exact h1.trans (pow_add_le hZ2 le_rfl h2)

/-- Exact trial count of `tabQ` (`MSATabDefs.lean:457`). -/
theorem tabQ_k_eq (tp : TabParams) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ) (q : ℚ) (t : ℕ) :
    (tabQ tp V P Dp n q t).tab.k = 27 + 12 * nL d := by
  simp only [tabQ, uadaTableC, PublicTable.append, readTableC, readBaseC, revTableC, revTableG,
    reqTableC, reqLabeledC, AH.LabeledTable.toPublic, AH.dummyTable, ContactAsm.ballReadQ,
    shiftTableC]
  ring

/-- Corrected `tabLawM_time` for `i : Fin (tabQ ...).tab.k` (matching `tabLawM_val` and `CITNM.LawHonest`). -/
theorem tabLawM_time_fin (tp : TabParams) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
      (n : ℕ) (q : ℚ) (t : ℕ) (i : Fin (tabQ tp V P Dp n q t).tab.k) (p : Option V) (c : V)
      (ℓ : Letter d) (T : List V),
      (tabLawM tp P n q i.val p c ℓ T).time ≤
        (Fintype.card V + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * kOf tp n q) := by
  obtain ⟨C, hC⟩ := tabLawM_time_bounded (d := d) tp
  refine ⟨C, fun V _ _ P Dp n q t i p c ℓ T => ?_⟩
  have hi : i.val < 27 + 12 * nL d := by rw [← tabQ_k_eq tp V P Dp n q t]; exact i.isLt
  exact hC V P n q i.val hi p c ℓ T

end MainBound

variable {d : ℕ} in
/-- Node proof of the restated frozen `tabLawM_time` (`MSATabNodes.lean:162`), statement verbatim. -/
theorem tabLawM_time_proof (tp : TabParams) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
      (n : ℕ) (q : ℚ) (t : ℕ) (i : Fin (tabQ tp V P Dp n q t).tab.k) (p : Option V) (c : V)
      (ℓ : Letter d) (T : List V),
      (tabLawM tp P n q i.val p c ℓ T).time ≤
        (Fintype.card V + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * kOf tp n q) :=
  tabLawM_time_fin tp

end CritFPTAS.MSATab
