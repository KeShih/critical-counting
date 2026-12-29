import CritFPTAS.MSATabMirror
import CritFPTAS.KEnum2N_darts
import CritFPTAS.klakitDefsEnum

/-! Node `tabRowM_time` (`MSATabNodes.lean:154`), proof. -/

/- Fixed-run specialization. The bound is uniform in P. Its graph primitive times use gT.
   MSARun supplies storedProblem with materialized rows. graphM and rootSlotsM are paid by
   the outer mirrors, so no edge-list scan belongs in this exponent. -/
set_option linter.unusedSectionVars false

namespace CritFPTAS.MSATab

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL flatMapL_val flatMapL_time flatMapL_time_le
  hc_mapL_time_le mapL_time_le_mem foldlL_time_le anyL anyL_time_le eqC eqC_time dedupL
  dedupL_val dedupL_time_le hc_sum_map_le_mul sizeQ_two)
open CritFPTAS.EngA (gT slotM_time memSM_time adjGM_time)
open CritFPTAS.MSA (TabParams)

private theorem flatMapL_time_le_mem {α β : Type} (f : α → TimeM (List β)) {c : ℕ}
    (l : List α) (hc : ∀ a ∈ l, (f a).time ≤ c) :
    (flatMapL f l).time ≤ l.length * (c + 1) + 1 := by
  rw [flatMapL_time]
  have := hc_sum_map_le_mul l (fun a => (f a).time) hc
  rw [Nat.mul_succ]; omega

section Ports

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

private theorem revPortM_time (P : DirectedProblem V d) (p : Option V) (x : V) :
    (revPortM P p x).time ≤ 3 * gT V d := by
  cases p with
  | none => simp [revPortM]
  | some y =>
    simp only [revPortM, time_bind, memSM_time, adjGM_time]
    split_ifs <;> simp <;> omega

private theorem slotPortsM_len (P : DirectedProblem V d) (p : Option V) (x : V) :
    (slotPortsM P p x).val.length ≤ d := by
  simp only [slotPortsM, val_bind]
  split_ifs
  · simp only [val_bind, mapL_val, val_pure, List.map_id', flatMapL_val, List.length_flatMap]
    refine (hc_sum_map_le_mul _ _ (c := 1) fun j _ => ?_).trans (by simp)
    cases (EngA.slotM P x p j).val with
    | none => simp
    | some u =>
      simp only [val_bind]
      split_ifs <;> simp
  · simp

private theorem slotPortsM_time (P : DirectedProblem V d) (p : Option V) (x : V) :
    (slotPortsM P p x).time ≤ 3 * (d + 2) * gT V d := by
  have hg := KEnum2.four_le_gT V d
  simp only [slotPortsM, time_bind, memSM_time]
  split_ifs
  · simp only [time_bind, mapL_val, val_pure, List.map_id']
    have hmap : (mapL (fun j : Fin d => (pure j : TimeM (Fin d))) (List.finRange d)).time =
        d + 1 := by
      rw [mapL_time]; simp
    have hfm : (flatMapL (fun j : Fin d => do
        let o ← EngA.slotM P x p j
        match o with
        | none => pure []
        | some u => do
          let b ← EngA.memSM P u
          if b then pure [u] else pure []) (List.finRange d)).time ≤
        2 * (d * gT V d) + d + 1 := by
      refine (flatMapL_time_le _ (c := 2 * gT V d) (fun j => ?_) _).trans ?_
      · simp only [time_bind, slotM_time]
        cases (EngA.slotM P x p j).val with
        | none => simp only [time_pure]; omega
        | some u =>
          simp only [time_bind, memSM_time]
          split_ifs <;> simp only [time_pure] <;> omega
      · rw [List.length_finRange]; exact le_of_eq (by ring)
    have hdg : 4 * d ≤ d * gT V d := by
      simpa [mul_comm] using Nat.mul_le_mul_left d hg
    have hrhs : 3 * (d + 2) * gT V d = 3 * (d * gT V d) + 6 * gT V d := by ring
    rw [hrhs]
    exact (Nat.add_le_add_left (Nat.add_le_add hmap.le hfm) _).trans (by omega)
  · simp only [time_pure, add_zero]
    have : 1 * gT V d ≤ 3 * (d + 2) * gT V d := Nat.mul_le_mul_right _ (by omega)
    omega

private theorem portsCM_len (P : DirectedProblem V d) (p : Option V) (x : V) :
    (portsCM P p x).val.length ≤ d + 1 := by
  simp only [portsCM, val_bind]
  have hs := slotPortsM_len P p x
  cases (revPortM P p x).val with
  | nil => simp only [val_pure]; omega
  | cons y ys => simp only [val_pure, List.length_cons]; omega

private theorem portsCM_time (P : DirectedProblem V d) (p : Option V) (x : V) :
    (portsCM P p x).time ≤ 5 * (d + 2) * gT V d := by
  have hr := revPortM_time P p x
  have hs := slotPortsM_time P p x
  have h3 : 3 * gT V d ≤ 2 * (d + 2) * gT V d := Nat.mul_le_mul_right _ (by omega)
  simp only [portsCM, time_bind]
  cases (revPortM P p x).val with
  | nil => simp only [time_pure, add_zero]; linarith only [hr, hs, h3]
  | cons y ys => simp only [time_pure, add_zero]; linarith only [hr, hs, h3]

private theorem portAtM_time (P : DirectedProblem V d) (q : Option V) (x : V) {j : ℕ}
    (hj : j < d + 2) :
    (portAtM P q x j).time ≤ 6 * (d + 2) * gT V d := by
  have hg := KEnum2.four_le_gT V d
  have hp := portsCM_time P q x
  have hl := portsCM_len P q x
  simp only [portAtM, getL, time_bind, time_charge]
  have hm : (mapL (fun y => (pure (some y) : TimeM (Option V))) (portsCM P q x).val).time =
      (portsCM P q x).val.length + 1 := by
    rw [mapL_time]; simp
  have h2 : 2 * (d + 2) ≤ (d + 2) * gT V d := by
    simpa [mul_comm] using Nat.mul_le_mul_left (d + 2) (by omega : 2 ≤ gT V d)
  linarith only [hp, hl, hm, hj, h2]

private theorem decodeFromCM_time (P : DirectedProblem V d) (u : V) (p₀ : Option V) :
    ∀ (σ : List (Fin (d + 2))) (q : Option V) (x : V),
      (decodeFromCM P u p₀ q x σ).time ≤ σ.length * (7 * (d + 2) * gT V d)
  | [], _, _ => by simp [decodeFromCM]
  | j :: σ, q, x => by
    have hg := KEnum2.four_le_gT V d
    have hj : j.val < d + 2 := j.isLt
    have hsd : Nat.size d ≤ d := size_le_self d
    have hs1 : Nat.size 1 = 1 := size_one
    have hsj : Nat.size j.val ≤ j.val := size_le_self j.val
    have hsd1 : Nat.size (d + 1) ≤ d + 1 := size_le_self (d + 1)
    have hport := portAtM_time P q x hj
    have h3 : 3 * (d + 2) ≤ (d + 2) * gT V d := by
      simpa [mul_comm] using Nat.mul_le_mul_left (d + 2) (by omega : 3 ≤ gT V d)
    simp only [decodeFromCM, addN, sizeN, time_bind, time_charge, val_charge, eqN_time,
      List.length_cons]
    have hrhs : (σ.length + 1) * (7 * (d + 2) * gT V d) =
        σ.length * (7 * (d + 2) * gT V d) + 7 * (d + 2) * gT V d := by ring
    split_ifs
    · have ih := decodeFromCM_time P u p₀ σ p₀ u
      linarith only [hsd, hs1, hsj, hsd1, hj, h3, ih, hrhs]
    · simp only [time_bind]
      cases (portAtM P q x j.val).val with
      | none =>
        have ih := decodeFromCM_time P u p₀ σ q x
        linarith only [hsd, hs1, hsj, hsd1, hj, hport, h3, ih, hrhs]
      | some y =>
        simp only [time_bind, time_pure, add_zero]
        have ih := decodeFromCM_time P u p₀ σ (some x) y
        linarith only [hsd, hs1, hsj, hsd1, hj, hport, h3, ih, hrhs]

private theorem decodeCM_time (P : DirectedProblem V d) (p : Option V) (u : V)
    (σ : List (Fin (d + 2))) :
    (decodeCM P p u σ).time ≤ σ.length * (7 * (d + 2) * gT V d) := by
  simp only [decodeCM, time_bind, time_pure, add_zero]
  exact decodeFromCM_time P u p σ p u

end Ports

/-! ## Request rows -/

section Req

private theorem strLM_len (d : ℕ) : ∀ q, (strLM d q).val.length = (d + 2) ^ q
  | 0 => rfl
  | q + 1 => by
    simp only [strLM, val_bind, mapL_val, val_pure, List.map_id', flatMapL_val, List.length_flatMap,
      List.length_map, strLM_len d q, List.map_const', List.sum_replicate, List.length_finRange,
      smul_eq_mul, pow_succ']

private theorem strLM_mem_len (d : ℕ) : ∀ q σ, σ ∈ (strLM d q).val → σ.length = q
  | 0, σ, h => by
    simp only [strLM, val_pure, List.mem_singleton] at h
    subst h; rfl
  | q + 1, σ, h => by
    simp only [strLM, val_bind, mapL_val, val_pure, List.map_id', flatMapL_val,
      List.mem_flatMap, List.mem_map] at h
    obtain ⟨a, -, σ', hσ', rfl⟩ := h
    simp [strLM_mem_len d q σ' hσ']

private theorem strLM_time (d : ℕ) : ∀ q, (strLM d q).time ≤ 10 * (d + 2) ^ q
  | 0 => by simp [strLM]
  | q + 1 => by
    simp only [strLM, time_bind, mapL_val, val_pure, List.map_id']
    have ih := strLM_time d q
    have hmap : (mapL (fun a : Fin (d + 2) => (pure a : TimeM (Fin (d + 2))))
        (List.finRange (d + 2))).time = d + 3 := by
      rw [mapL_time]; simp
    have hfm : (flatMapL (fun a => mapL (fun σ => pure (a :: σ)) (strLM d q).val)
        (List.finRange (d + 2))).time ≤ (d + 2) * (d + 2) ^ q + 2 * (d + 2) + 1 := by
      refine (flatMapL_time_le _ (c := (d + 2) ^ q + 1) (fun a => ?_) _).trans ?_
      · rw [mapL_time]; simp [strLM_len d q]
      · rw [List.length_finRange]; exact le_of_eq (by ring)
    have hpow : 1 ≤ (d + 2) ^ q := Nat.one_le_pow _ _ (by omega)
    have h2P : 2 * (d + 2) ^ q ≤ (d + 2) * (d + 2) ^ q := Nat.mul_le_mul_right _ (by omega)
    have hdP : d + 2 ≤ (d + 2) * (d + 2) ^ q := Nat.le_mul_of_pos_right _ hpow
    have hpow' : (d + 2) ^ (q + 1) = (d + 2) * (d + 2) ^ q := pow_succ' _ _
    linarith only [ih, hmap, hfm, hpow, h2P, hdP, hpow']

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

private theorem reqAddrM_time (P : DirectedProblem V d) (p : Option V) (c : V) (q : ℕ)
    (σ : List (Fin (d + 2))) (hσ : σ.length = q) :
    (reqAddrM P p c q σ).time ≤ (q + 1) * (8 * (d + 2) * gT V d) := by
  have hg := KEnum2.four_le_gT V d
  have hsq : Nat.size q ≤ q := size_le_self q
  have hdec := decodeCM_time P p c σ
  rw [hσ] at hdec
  have h1 : 1 ≤ (d + 2) * gT V d := Nat.mul_pos (by omega) (by omega)
  have h2 : q ≤ q * ((d + 2) * gT V d) := Nat.le_mul_of_pos_right q h1
  have hrhs : (q + 1) * (8 * (d + 2) * gT V d) =
      8 * (q * ((d + 2) * gT V d)) + 8 * ((d + 2) * gT V d) := by ring
  have hdec' : (decodeCM P p c σ).time ≤ 7 * (q * ((d + 2) * gT V d)) :=
    hdec.trans (le_of_eq (by ring))
  simp only [reqAddrM, time_bind, eqN_time, sizeN, Nat.size_zero]
  split_ifs
  · simp only [time_pure, add_zero]; linarith only [hsq, h1, h2, hrhs]
  · linarith only [hsq, h1, h2, hdec', hrhs]

private theorem reqRowM_time (P : DirectedProblem V d) (Q : ℕ) (p : Option V) (c : V) :
    (reqRowM P Q p c).time ≤ 11 * (Q + 2) ^ 2 * (d + 2) ^ (Q + 1) * gT V d := by
  have hg := KEnum2.four_le_gT V d
  have hsQ : Nat.size Q ≤ Q := size_le_self Q
  have hs1 : Nat.size 1 = 1 := size_one
  simp only [reqRowM, addN, sizeN, time_bind, time_charge, val_charge, mapL_val, val_pure,
    List.map_id']
  have hmap : (mapL (fun q : Fin (Q + 1) => (pure q : TimeM (Fin (Q + 1))))
      (List.finRange (Q + 1))).time = Q + 2 := by
    rw [mapL_time]; simp
  have hpow1 : 1 ≤ (d + 2) ^ Q := Nat.one_le_pow _ _ (by omega)
  have hB : 8 ≤ (d + 2) * gT V d := Nat.mul_le_mul (by omega : 2 ≤ d + 2) hg
  have hfm : (flatMapL (fun q : Fin (Q + 1) => do
      let S ← strLM d q.val
      mapL (fun σ => reqAddrM P p c q.val σ) S) (List.finRange (Q + 1))).time ≤
      10 * ((Q + 1) ^ 2 * ((d + 2) ^ (Q + 1) * gT V d)) + Q + 2 := by
    refine (flatMapL_time_le _ (c := 10 * ((Q + 1) * (d + 2) ^ Q * ((d + 2) * gT V d)))
      (fun q => ?_) _).trans ?_
    · have hqQ : q.val ≤ Q := Nat.le_of_lt_succ q.isLt
      have hpowq : (d + 2) ^ q.val ≤ (d + 2) ^ Q := Nat.pow_le_pow_right (by omega) hqQ
      have hstr := (strLM_time d q.val).trans (Nat.mul_le_mul_left 10 hpowq)
      have hmap2 := mapL_time_le_mem (fun σ => reqAddrM P p c q.val σ) (strLM d q.val).val
        (c := (Q + 1) * (8 * (d + 2) * gT V d)) fun σ hσ =>
          (reqAddrM_time P p c q.val σ (strLM_mem_len d q.val σ hσ)).trans
            (Nat.mul_le_mul_right _ (by omega))
      rw [strLM_len d q.val] at hmap2
      have hmap2' : (mapL (fun σ => reqAddrM P p c q.val σ) (strLM d q.val).val).time ≤
          8 * ((Q + 1) * (d + 2) ^ Q * ((d + 2) * gT V d)) + (d + 2) ^ Q + 1 :=
        hmap2.trans ((Nat.add_le_add_right (Nat.mul_le_mul_right _ hpowq) 1).trans
          (le_of_eq (by ring)))
      have hPB : 8 * (d + 2) ^ Q ≤ (Q + 1) * (d + 2) ^ Q * ((d + 2) * gT V d) := by
        calc 8 * (d + 2) ^ Q = 1 * (d + 2) ^ Q * 8 := by ring
          _ ≤ (Q + 1) * (d + 2) ^ Q * ((d + 2) * gT V d) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hB
      simp only [time_bind]
      linarith only [hstr, hmap2', hpow1, hPB]
    · rw [List.length_finRange]
      refine le_of_eq ?_
      rw [pow_succ]; ring
  have hD : 8 ≤ (d + 2) ^ (Q + 1) * gT V d := by
    have : 2 ≤ (d + 2) ^ (Q + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_left _ hpow1 |>.trans' (by omega)
    exact Nat.mul_le_mul this hg
  have hQsq : (Q + 1) ^ 2 ≤ (Q + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h10 : (Q + 1) ^ 2 * ((d + 2) ^ (Q + 1) * gT V d) ≤
      (Q + 2) ^ 2 * ((d + 2) ^ (Q + 1) * gT V d) := Nat.mul_le_mul_right _ hQsq
  have h3 : 3 * (Q + 2) ≤ (Q + 2) ^ 2 * ((d + 2) ^ (Q + 1) * gT V d) := by
    calc 3 * (Q + 2) ≤ (Q + 2) * (Q + 2) * 8 := by nlinarith
      _ = (Q + 2) ^ 2 * 8 := by ring
      _ ≤ (Q + 2) ^ 2 * ((d + 2) ^ (Q + 1) * gT V d) := Nat.mul_le_mul_left _ hD
  have hrhs : 11 * (Q + 2) ^ 2 * (d + 2) ^ (Q + 1) * gT V d =
      11 * ((Q + 2) ^ 2 * ((d + 2) ^ (Q + 1) * gT V d)) := by ring
  linarith only [hsQ, hs1, hmap, hfm, h10, h3, hrhs]

end Req

/-! ## Simple paths and reverse rows -/

section Rev

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

private theorem pathStepM_len (P : DirectedProblem V d) (L : List (List V × (Option V × V))) :
    (pathStepM P L).val.length ≤ L.length * (d + 1) := by
  simp only [pathStepM, flatMapL_val, List.length_flatMap]
  refine hc_sum_map_le_mul L _ fun e _ => ?_
  simp only [val_bind, flatMapL_val, List.length_flatMap]
  refine (hc_sum_map_le_mul _ _ (c := 1) fun y _ => ?_).trans ?_
  · split_ifs <;> simp
  · rw [mul_one]; exact portsCM_len P e.2.1 e.2.2

private theorem pathStepM_mem_len (P : DirectedProblem V d) (L : List (List V × (Option V × V)))
    {m : ℕ} (hL : ∀ e ∈ L, e.1.length = m) :
    ∀ e' ∈ (pathStepM P L).val, e'.1.length = m + 1 := by
  intro e' he'
  simp only [pathStepM, flatMapL_val, List.mem_flatMap, val_bind] at he'
  obtain ⟨e, he, y, -, hy⟩ := he'
  split_ifs at hy
  · simp at hy
  · simp only [val_pure, List.mem_singleton] at hy
    subst hy
    simp [hL e he]

private theorem pathStepM_time (P : DirectedProblem V d) (L : List (List V × (Option V × V)))
    {m : ℕ} (hL : ∀ e ∈ L, e.1.length = m) :
    (pathStepM P L).time ≤ (L.length + 1) * (9 * (d + 2) * (m + 1) * gT V d) := by
  have hg := KEnum2.four_le_gT V d
  set C := (d + 2) * (m + 1) * gT V d with hC_def
  have hC1 : 1 ≤ C := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  unfold pathStepM
  refine (flatMapL_time_le_mem _ (c := 8 * C) L fun e he => ?_).trans ?_
  · simp only [time_bind]
    have hp := portsCM_time P e.2.1 e.2.2
    have hpl := portsCM_len P e.2.1 e.2.2
    have hp' : (portsCM P e.2.1 e.2.2).time ≤ 5 * C := by
      refine hp.trans ?_
      rw [hC_def]
      calc 5 * (d + 2) * gT V d = 5 * ((d + 2) * 1 * gT V d) := by ring
        _ ≤ 5 * ((d + 2) * (m + 1) * gT V d) := by gcongr; omega
    have hfm : (flatMapL (fun y => do
        let b ← anyL (eqC (gT V d) y) e.1
        if b then pure [] else pure [(y :: e.1, (some e.2.2, y))])
        (portsCM P e.2.1 e.2.2).val).time ≤ 3 * C := by
      have h1 : (flatMapL (fun y => do
          let b ← anyL (eqC (gT V d) y) e.1
          if b then pure [] else pure [(y :: e.1, (some e.2.2, y))])
          (portsCM P e.2.1 e.2.2).val).time ≤
          (d + 1) * ((m + 1) * (2 * gT V d) + 1) + 1 := by
        refine (flatMapL_time_le _ (c := (m + 1) * (2 * gT V d)) (fun y => ?_) _).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hpl) 1)
        simp only [time_bind]
        have hany := anyL_time_le (eqC (gT V d) y) (c := gT V d) (fun _ => le_rfl) e.1
        rw [hL e he] at hany
        have hmg : m ≤ m * gT V d := Nat.le_mul_of_pos_right m (by omega)
        have hb : m * (gT V d + 1) + 1 ≤ (m + 1) * (2 * gT V d) := by
          have e1 : m * (gT V d + 1) = m * gT V d + m := by ring
          have e2 : (m + 1) * (2 * gT V d) = 2 * (m * gT V d) + 2 * gT V d := by ring
          linarith only [e1, e2, hmg, hg]
        split_ifs <;> simp only [time_pure, add_zero] <;> exact hany.trans hb
      have h2 : (d + 1) * ((m + 1) * (2 * gT V d) + 1) + 1 =
          2 * ((d + 1) * (m + 1) * gT V d) + (d + 2) := by ring
      have h3 : (d + 1) * (m + 1) * gT V d ≤ C := by
        rw [hC_def]; gcongr; omega
      have h4 : d + 2 ≤ C := by
        rw [hC_def]
        calc d + 2 = (d + 2) * 1 * 1 := by ring
          _ ≤ (d + 2) * (m + 1) * gT V d := by gcongr <;> omega
      linarith only [h1, h2, h3, h4]
    linarith only [hp', hfm]
  · have hLC : L.length ≤ L.length * C := Nat.le_mul_of_pos_right _ hC1
    have e1 : L.length * (8 * C + 1) + 1 = 8 * (L.length * C) + L.length + 1 := by ring
    have e2 : (L.length + 1) * (9 * (d + 2) * (m + 1) * gT V d) =
        9 * (L.length * C) + 9 * C := by rw [hC_def]; ring
    linarith only [hC1, hLC, e1, e2]

private theorem pathsIterM_len (P : DirectedProblem V d) (p : Option V) (u : V) :
    ∀ b, (pathsIterM P p u b).val.length ≤ (d + 2) ^ b
  | 0 => by simp [pathsIterM]
  | b + 1 => by
    simp only [pathsIterM, val_bind]
    have h1 := pathStepM_len P (pathsIterM P p u b).val
    have h2 := pathsIterM_len P p u b
    have h3 : (pathsIterM P p u b).val.length * (d + 1) ≤ (d + 2) ^ b * (d + 2) :=
      Nat.mul_le_mul h2 (by omega)
    rw [pow_succ]; exact h1.trans h3

private theorem pathsIterM_mem_len (P : DirectedProblem V d) (p : Option V) (u : V) :
    ∀ b e, e ∈ (pathsIterM P p u b).val → e.1.length = b + 1
  | 0, e, he => by
    simp only [pathsIterM, val_pure, List.mem_singleton] at he
    subst he; rfl
  | b + 1, e, he => by
    simp only [pathsIterM, val_bind] at he
    exact pathStepM_mem_len P _ (pathsIterM_mem_len P p u b) e he

private theorem pathsIterM_time (P : DirectedProblem V d) (p : Option V) (u : V) :
    ∀ b, (pathsIterM P p u b).time ≤ 36 * (b + 1) * (d + 2) ^ b * gT V d
  | 0 => by simp [pathsIterM]
  | b + 1 => by
    simp only [pathsIterM, time_bind]
    have ih := pathsIterM_time P p u b
    have hlen := pathsIterM_len P p u b
    have hstep := pathStepM_time P (pathsIterM P p u b).val (pathsIterM_mem_len P p u b)
    have hpow1 : 1 ≤ (d + 2) ^ b := Nat.one_le_pow _ _ (by omega)
    have hstep' : (pathStepM P (pathsIterM P p u b).val).time ≤
        18 * (b + 2) * (d + 2) ^ (b + 1) * gT V d := by
      refine hstep.trans ?_
      calc ((pathsIterM P p u b).val.length + 1) * (9 * (d + 2) * (b + 1 + 1) * gT V d)
          ≤ (2 * (d + 2) ^ b) * (9 * (d + 2) * (b + 2) * gT V d) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 18 * (b + 2) * ((d + 2) ^ b * (d + 2)) * gT V d := by ring
        _ = 18 * (b + 2) * (d + 2) ^ (b + 1) * gT V d := by rw [pow_succ]
    have ih' : (pathsIterM P p u b).time ≤ 18 * (b + 2) * (d + 2) ^ (b + 1) * gT V d := by
      have h1 : 2 * (b + 1) ≤ (b + 2) * (d + 2) := by
        calc 2 * (b + 1) ≤ (b + 2) * 2 := by omega
          _ ≤ (b + 2) * (d + 2) := Nat.mul_le_mul_left _ (by omega)
      calc (pathsIterM P p u b).time
          ≤ 36 * (b + 1) * (d + 2) ^ b * gT V d := ih
        _ = 18 * (2 * (b + 1)) * (d + 2) ^ b * gT V d := by ring
        _ ≤ 18 * ((b + 2) * (d + 2)) * (d + 2) ^ b * gT V d := by gcongr
        _ = 18 * (b + 2) * ((d + 2) ^ b * (d + 2)) * gT V d := by ring
        _ = 18 * (b + 2) * (d + 2) ^ (b + 1) * gT V d := by rw [pow_succ]
    have hrhs : 36 * (b + 1 + 1) * (d + 2) ^ (b + 1) * gT V d =
        18 * (b + 2) * (d + 2) ^ (b + 1) * gT V d +
        18 * (b + 2) * (d + 2) ^ (b + 1) * gT V d := by ring
    linarith only [ih', hstep', hrhs]

private theorem simplePathsCM_time (P : DirectedProblem V d) (p : Option V) (u : V) (b : ℕ) :
    (simplePathsCM P p u b).time ≤ 40 * (b + 1) * (d + 2) ^ b * gT V d := by
  have hg := KEnum2.four_le_gT V d
  have hpow1 : 1 ≤ (d + 2) ^ b := Nat.one_le_pow _ _ (by omega)
  simp only [simplePathsCM, time_bind]
  have hp := pathsIterM_time P p u b
  have hlen := pathsIterM_len P p u b
  have hmap : (mapL (fun e => revLM e.1) (pathsIterM P p u b).val).time ≤
      4 * (b + 1) * (d + 2) ^ b * gT V d := by
    have h1 : (mapL (fun e => revLM e.1) (pathsIterM P p u b).val).time ≤
        (d + 2) ^ b * (b + 3) + 1 := by
      refine (mapL_time_le_mem (fun e => revLM e.1) (pathsIterM P p u b).val (c := b + 2)
        fun e he => ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
      have hrev := foldlL_time_le (fun acc a => (pure (a :: acc) : TimeM (List V)))
        (c := 0) (fun _ _ => le_rfl) [] e.1
      rw [pathsIterM_mem_len P p u b e he] at hrev
      simpa [revLM] using hrev
    have h2 : (d + 2) ^ b * (b + 3) + 1 ≤ 4 * (b + 1) * (d + 2) ^ b := by
      have : (d + 2) ^ b * (b + 3) ≤ 3 * (b + 1) * (d + 2) ^ b := by
        calc (d + 2) ^ b * (b + 3) = (b + 3) * (d + 2) ^ b := mul_comm _ _
          _ ≤ (3 * (b + 1)) * (d + 2) ^ b := Nat.mul_le_mul_right _ (by omega)
      have : 1 ≤ (b + 1) * (d + 2) ^ b := Nat.mul_pos (by omega) hpow1
      linarith
    exact h1.trans (h2.trans (Nat.le_mul_of_pos_right _ (by omega)))
  linarith only [hp, hmap]

private theorem revRowM_time (P : DirectedProblem V d) (H : ℕ) (p : Option V) (c : V) :
    (revRowM P H p c).time ≤ 44 * (H + 1) ^ 2 * (d + 2) ^ H * gT V d := by
  have hg := KEnum2.four_le_gT V d
  have hpow1 : 1 ≤ (d + 2) ^ H := Nat.one_le_pow _ _ (by omega)
  simp only [revRowM, time_bind, time_pure, add_zero]
  have hlens : (lensM H).time ≤ H * (H + 3) + 1 := by
    unfold lensM
    refine (hc_mapL_time_le _ (c := H + 2) (fun j => ?_) _).trans (by simp)
    simp only [addN, sizeN, time_charge]
    have := size_le_self j.val
    have := size_one
    have := j.isLt
    omega
  have hlen_bs : (lensM H).val.length = H := by simp [lensM]
  have hmem_bs : ∀ b ∈ (lensM H).val, b ≤ H := by
    intro b hb
    simp only [lensM, addN, mapL_val, val_charge, List.mem_map, List.mem_finRange, true_and] at hb
    obtain ⟨j, rfl⟩ := hb
    exact j.isLt
  have hfm : (flatMapL (fun b => simplePathsCM P p c b) (lensM H).val).time ≤
      40 * (H + 1) ^ 2 * (d + 2) ^ H * gT V d + H + 1 := by
    have h1 : (flatMapL (fun b => simplePathsCM P p c b) (lensM H).val).time ≤
        H * (40 * (H + 1) * (d + 2) ^ H * gT V d + 1) + 1 := by
      refine (flatMapL_time_le_mem _ (c := 40 * (H + 1) * (d + 2) ^ H * gT V d) (lensM H).val
        fun b hb => ?_).trans (by rw [hlen_bs])
      have hbH := hmem_bs b hb
      have hpowb : (d + 2) ^ b ≤ (d + 2) ^ H := Nat.pow_le_pow_right (by omega) hbH
      exact (simplePathsCM_time P p c b).trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_left 40 (by omega)) hpowb))
    have h2 : H * (40 * (H + 1) * (d + 2) ^ H * gT V d) ≤
        40 * (H + 1) ^ 2 * (d + 2) ^ H * gT V d := by
      calc H * (40 * (H + 1) * (d + 2) ^ H * gT V d)
          = 40 * (H * (H + 1)) * (d + 2) ^ H * gT V d := by ring
        _ ≤ 40 * ((H + 1) * (H + 1)) * (d + 2) ^ H * gT V d := by gcongr; omega
        _ = 40 * (H + 1) ^ 2 * (d + 2) ^ H * gT V d := by ring
    have e : H * (40 * (H + 1) * (d + 2) ^ H * gT V d + 1) + 1 =
        H * (40 * (H + 1) * (d + 2) ^ H * gT V d) + H + 1 := by ring
    linarith only [h1, h2, e]
  have hsmall : H * (H + 3) + 1 + H + 1 ≤ 4 * (H + 1) ^ 2 * (d + 2) ^ H * gT V d := by
    have h1 : H * (H + 3) + 1 + H + 1 ≤ 4 * (H + 1) ^ 2 := by nlinarith
    have h2 : 1 ≤ (d + 2) ^ H * gT V d := Nat.mul_pos hpow1 (by omega)
    calc H * (H + 3) + 1 + H + 1 ≤ 4 * (H + 1) ^ 2 := h1
      _ ≤ 4 * (H + 1) ^ 2 * ((d + 2) ^ H * gT V d) := Nat.le_mul_of_pos_right _ h2
      _ = 4 * (H + 1) ^ 2 * (d + 2) ^ H * gT V d := by ring
  linarith only [hlens, hfm, hsmall]

end Rev

/-! ## Ball list -/

section Ball

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

private theorem dartRevM_len (P : DirectedProblem V d) (x : Option V × V) :
    (dartRevM P x).val.length ≤ 1 := by
  unfold dartRevM
  cases x.1 with
  | none => simp
  | some y =>
    simp only [val_bind]
    split_ifs <;> simp

private theorem dartRevM_time (P : DirectedProblem V d) (x : Option V × V) :
    (dartRevM P x).time ≤ 2 * gT V d := by
  unfold dartRevM
  cases x.1 with
  | none => simp
  | some y =>
    simp only [time_bind, memSM_time, adjGM_time]
    split_ifs <;> simp <;> omega

private theorem ballStepM_len (P : DirectedProblem V d) (L : List (Option V × V)) :
    (ballStepM P L).val.length ≤ L.length * (d + 2) := by
  simp only [ballStepM, mulN, addN, val_bind, val_charge, dedupL_val]
  refine (List.Sublist.length_le (List.dedup_sublist _)).trans ?_
  simp only [flatMapL_val, List.length_flatMap]
  refine hc_sum_map_le_mul L _ fun x _ => ?_
  simp only [val_bind, flatMapL_val, val_pure, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_append, List.length_cons, List.length_nil]
  have hs : (KEnum2.dartSuccM P x).val.length ≤ d := by
    rw [KEnum2.dartSuccM_val]; exact KEnum.N.dartsQM_time_le_lenSucc P x
  have hr := dartRevM_len P x
  omega

private theorem ballStepM_time (P : DirectedProblem V d) (L : List (Option V × V)) :
    (ballStepM P L).time ≤ 11 * ((L.length + 1) * (d + 2)) ^ 2 * (gT V d) ^ 2 := by
  have hg := KEnum2.four_le_gT V d
  simp only [ballStepM, mulN, addN, sizeN, time_bind, time_charge, val_charge]
  set M := (flatMapL (fun x => do
    let s ← KEnum2.dartSuccM P x
    let r ← dartRevM P x
    flatMapL (fun l => pure l) [[x], s, r]) L) with hM
  set S := ((L.length + 1) * (d + 2)) ^ 2 with hS_def
  set G := (gT V d) ^ 2 with hG_def
  have hS1 : 1 ≤ S := by
    rw [hS_def]; exact Nat.one_le_pow 2 _ (Nat.mul_pos (by omega) (by omega))
  have hG1 : 1 ≤ G := by rw [hG_def]; nlinarith
  have hgG : gT V d ≤ G := by rw [hG_def]; nlinarith
  have hlin : (L.length + 1) * (d + 2) ≤ S := by
    rw [hS_def, sq]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hMlen : M.val.length ≤ L.length * (d + 2) := by
    simp only [hM, flatMapL_val, List.length_flatMap]
    refine hc_sum_map_le_mul L _ fun x _ => ?_
    simp only [val_bind, flatMapL_val, val_pure, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, List.length_cons, List.length_nil]
    have hs : (KEnum2.dartSuccM P x).val.length ≤ d := by
      rw [KEnum2.dartSuccM_val]; exact KEnum.N.dartsQM_time_le_lenSucc P x
    have hr := dartRevM_len P x
    omega
  have hMtime : M.time ≤ 5 * (S * G) := by
    have h1 : M.time ≤ L.length * (4 * (d + 2) * gT V d + 1) + 1 := by
      refine flatMapL_time_le _ (c := 4 * (d + 2) * gT V d) (fun x => ?_) L
      simp only [time_bind]
      have hs := KEnum2.N.dartSuccM_time_le P x
      have hr := dartRevM_time P x
      have hfl : (flatMapL (fun l => (pure l : TimeM (List (Option V × V))))
          [[x], (KEnum2.dartSuccM P x).val, (dartRevM P x).val]).time = 4 := by
        rw [flatMapL_time]; simp
      have hdg : 4 * d ≤ d * gT V d := by
        simpa [mul_comm] using Nat.mul_le_mul_left d hg
      have e1 : d * (2 * gT V d + 1) = 2 * (d * gT V d) + d := by ring
      have e2 : 4 * (d + 2) * gT V d = 4 * (d * gT V d) + 8 * gT V d := by ring
      linarith only [hs, hr, hfl, hg, hdg, e1, e2]
    have h2 : L.length * (4 * (d + 2) * gT V d + 1) + 1 ≤
        5 * ((L.length + 1) * (d + 2) * gT V d) := by
      have hL1 : L.length + 1 ≤ (L.length + 1) * ((d + 2) * gT V d) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
      have e1 : L.length * (4 * (d + 2) * gT V d + 1) + 1 =
          4 * (L.length * ((d + 2) * gT V d)) + (L.length + 1) := by ring
      have e2 : (L.length + 1) * (d + 2) * gT V d =
          L.length * ((d + 2) * gT V d) + (d + 2) * gT V d := by ring
      have e3 : (L.length + 1) * ((d + 2) * gT V d) = (L.length + 1) * (d + 2) * gT V d := by ring
      linarith only [hL1, e1, e2, e3, Nat.zero_le ((d + 2) * gT V d)]
    have h3 : (L.length + 1) * (d + 2) * gT V d ≤ S * G := Nat.mul_le_mul hlin hgG
    linarith only [h1, h2, h3]
  have hded : (dedupL (2 * gT V d + 1) M.val).time ≤ S * G := by
    refine (dedupL_time_le (2 * gT V d + 1) M.val).trans ?_
    have hMle : M.val.length + 1 ≤ (L.length + 1) * (d + 2) := by
      have : L.length * (d + 2) + (d + 2) = (L.length + 1) * (d + 2) := by ring
      omega
    have h1 : (M.val.length + 1) ^ 2 ≤ S := by rw [hS_def]; exact Nat.pow_le_pow_left hMle 2
    have h2 : 2 * gT V d + 1 + 2 ≤ G := by rw [hG_def]; nlinarith
    exact Nat.mul_le_mul h1 h2
  have hmul : (Nat.size 2 + Nat.size (gT V d) + 1) ^ 2 ≤ 4 * (S * G) := by
    have hs2 : Nat.size 2 ≤ 2 := size_le_self 2
    have hsg : Nat.size (gT V d) ≤ gT V d := size_le_self _
    have h1 : (Nat.size 2 + Nat.size (gT V d) + 1) ^ 2 ≤ 4 * G := by
      rw [hG_def]
      calc (Nat.size 2 + Nat.size (gT V d) + 1) ^ 2 ≤ (2 * gT V d) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
        _ = 4 * (gT V d) ^ 2 := by ring
    exact h1.trans (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left G hS1))
  have hadd : Nat.size (2 * gT V d) + Nat.size 1 + 1 ≤ S * G := by
    have hs2g : Nat.size (2 * gT V d) ≤ 2 * gT V d := size_le_self _
    have hs1 : Nat.size 1 = 1 := size_one
    have h1 : Nat.size (2 * gT V d) + Nat.size 1 + 1 ≤ G := by rw [hG_def]; nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left G hS1)
  have hrhs : 11 * S * G = 11 * (S * G) := by ring
  linarith only [hMtime, hded, hmul, hadd, hrhs]

private theorem ballIterM_len (P : DirectedProblem V d) :
    ∀ (r : ℕ) (L : List (Option V × V)), (ballIterM P r L).val.length ≤ L.length * (d + 2) ^ r
  | 0, L => by simp [ballIterM]
  | r + 1, L => by
    simp only [ballIterM, val_bind]
    calc (ballIterM P r (ballStepM P L).val).val.length
        ≤ (ballStepM P L).val.length * (d + 2) ^ r := ballIterM_len P r _
      _ ≤ (L.length * (d + 2)) * (d + 2) ^ r := Nat.mul_le_mul_right _ (ballStepM_len P L)
      _ = L.length * (d + 2) ^ (r + 1) := by rw [pow_succ', mul_assoc]

private theorem ballIterM_time (P : DirectedProblem V d) :
    ∀ (r : ℕ) (L : List (Option V × V)),
      (ballIterM P r L).time ≤ 11 * r * ((L.length + 1) * (d + 2) ^ r) ^ 2 * (gT V d) ^ 2
  | 0, L => by simp [ballIterM]
  | r + 1, L => by
    simp only [ballIterM, time_bind]
    have hstep := ballStepM_time P L
    have hblen := ballStepM_len P L
    have ih := ballIterM_time P r (ballStepM P L).val
    have h1 : (L.length + 1) * (d + 2) ≤ (L.length + 1) * (d + 2) ^ (r + 1) := by
      have : d + 2 ≤ (d + 2) ^ (r + 1) := by
        rw [pow_succ']; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
      exact Nat.mul_le_mul_left _ this
    have h2 : ((ballStepM P L).val.length + 1) * (d + 2) ^ r ≤
        (L.length + 1) * (d + 2) ^ (r + 1) := by
      have hblen1 : (ballStepM P L).val.length + 1 ≤ (L.length + 1) * (d + 2) := by
        have : L.length * (d + 2) + (d + 2) = (L.length + 1) * (d + 2) := by ring
        omega
      calc ((ballStepM P L).val.length + 1) * (d + 2) ^ r
          ≤ ((L.length + 1) * (d + 2)) * (d + 2) ^ r := Nat.mul_le_mul_right _ hblen1
        _ = (L.length + 1) * (d + 2) ^ (r + 1) := by rw [pow_succ', mul_assoc]
    have hsq1 : ((L.length + 1) * (d + 2)) ^ 2 ≤ ((L.length + 1) * (d + 2) ^ (r + 1)) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    have hsq2 : (((ballStepM P L).val.length + 1) * (d + 2) ^ r) ^ 2 ≤
        ((L.length + 1) * (d + 2) ^ (r + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
    have hstep' : (ballStepM P L).time ≤
        11 * ((L.length + 1) * (d + 2) ^ (r + 1)) ^ 2 * (gT V d) ^ 2 :=
      hstep.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 11 hsq1))
    have ih' : (ballIterM P r (ballStepM P L).val).time ≤
        11 * r * ((L.length + 1) * (d + 2) ^ (r + 1)) ^ 2 * (gT V d) ^ 2 :=
      ih.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (11 * r) hsq2))
    have hrhs : 11 * (r + 1) * ((L.length + 1) * (d + 2) ^ (r + 1)) ^ 2 * (gT V d) ^ 2 =
        11 * ((L.length + 1) * (d + 2) ^ (r + 1)) ^ 2 * (gT V d) ^ 2 +
        11 * r * ((L.length + 1) * (d + 2) ^ (r + 1)) ^ 2 * (gT V d) ^ 2 := by ring
    linarith only [hstep', ih', hrhs]

private theorem ballLM_time (P : DirectedProblem V d) (r : ℕ) (p : Option V) (c : V) :
    (ballLM P r p c).time ≤ (44 * r + 10) * (d + 2) ^ (2 * r) * (gT V d) ^ 2 := by
  have hg := KEnum2.four_le_gT V d
  have hpow1 : 1 ≤ (d + 2) ^ r := Nat.one_le_pow _ _ (by omega)
  have hpow2 : (d + 2) ^ (2 * r) = ((d + 2) ^ r) ^ 2 := by rw [mul_comm, pow_mul]
  have hpow21 : 1 ≤ (d + 2) ^ (2 * r) := Nat.one_le_pow _ _ (by omega)
  have hP12 : (d + 2) ^ r ≤ (d + 2) ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
  have hG1 : 1 ≤ (gT V d) ^ 2 := by nlinarith
  have hgG : gT V d ≤ (gT V d) ^ 2 := by nlinarith
  have hgPG : gT V d ≤ (d + 2) ^ (2 * r) * (gT V d) ^ 2 :=
    hgG.trans (Nat.le_mul_of_pos_left _ hpow21)
  simp only [ballLM, time_bind, memSM_time]
  split_ifs
  · simp only [time_bind, mapL_val, val_pure]
    have hit := ballIterM_time P r [(p, c)]
    have hlen := ballIterM_len P r [(p, c)]
    simp only [List.length_singleton, one_mul] at hit hlen
    have hit' : (ballIterM P r [(p, c)]).time ≤
        44 * r * ((d + 2) ^ (2 * r) * (gT V d) ^ 2) := by
      refine hit.trans (le_of_eq ?_)
      rw [hpow2]; ring
    have hmap : (mapL (fun x : Option V × V => (pure x.2 : TimeM V))
        (ballIterM P r [(p, c)]).val).time ≤ 2 * ((d + 2) ^ (2 * r) * (gT V d) ^ 2) := by
      rw [mapL_time]; simp only [time_pure, List.map_const', List.sum_replicate, smul_eq_mul,
        mul_zero, zero_add]
      have h1 : (ballIterM P r [(p, c)]).val.length + 1 ≤ 2 * (d + 2) ^ (2 * r) := by omega
      exact h1.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ hG1))
    have hded : (dedupL (gT V d) ((ballIterM P r [(p, c)]).val.map fun x => x.2)).time ≤
        2 * ((d + 2) ^ (2 * r) * (gT V d) ^ 2) := by
      refine (dedupL_time_le (gT V d) _).trans ?_
      rw [List.length_map]
      have hsq : ((ballIterM P r [(p, c)]).val.length + 1) ^ 2 ≤ 4 * (d + 2) ^ (2 * r) := by
        calc ((ballIterM P r [(p, c)]).val.length + 1) ^ 2 ≤ (2 * (d + 2) ^ r) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
          _ = 4 * ((d + 2) ^ r) ^ 2 := by ring
          _ = 4 * (d + 2) ^ (2 * r) := by rw [hpow2]
      have hg2 : 2 * (gT V d + 2) ≤ (gT V d) ^ 2 := by nlinarith
      calc ((ballIterM P r [(p, c)]).val.length + 1) ^ 2 * (gT V d + 2)
          ≤ (4 * (d + 2) ^ (2 * r)) * (gT V d + 2) := Nat.mul_le_mul_right _ hsq
        _ = 2 * (d + 2) ^ (2 * r) * (2 * (gT V d + 2)) := by ring
        _ ≤ 2 * (d + 2) ^ (2 * r) * (gT V d) ^ 2 := Nat.mul_le_mul_left _ hg2
        _ = 2 * ((d + 2) ^ (2 * r) * (gT V d) ^ 2) := by ring
    have hrhs : (44 * r + 10) * (d + 2) ^ (2 * r) * (gT V d) ^ 2 =
        44 * r * ((d + 2) ^ (2 * r) * (gT V d) ^ 2) +
        10 * ((d + 2) ^ (2 * r) * (gT V d) ^ 2) := by ring
    linarith only [hgPG, hit', hmap, hded, hrhs]
  · simp only [time_pure, add_zero]
    calc gT V d ≤ (d + 2) ^ (2 * r) * (gT V d) ^ 2 := hgPG
      _ ≤ (44 * r + 10) * ((d + 2) ^ (2 * r) * (gT V d) ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
      _ = (44 * r + 10) * (d + 2) ^ (2 * r) * (gT V d) ^ 2 := by ring

end Ball

/-! ## Target, base row, read row, and `kOfM` -/

section ReadAndK

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

private theorem targetM_time (P : DirectedProblem V d) (p : Option V) (c : V) (ℓ : Letter d) :
    (targetM P p c ℓ).time ≤ 3 * gT V d := by
  simp only [targetM, time_bind, slotM_time]
  cases (EngA.slotM P c p (ℓ.1 ℓ.2)).val with
  | none => simp only [time_pure]; omega
  | some x =>
    simp only [time_bind, memSM_time]
    split_ifs <;> simp only [time_pure] <;> omega

private theorem baseRowM_time (P : DirectedProblem V d) (H Q r₁ : ℕ) (p : Option V) (c : V) :
    (baseRowM P H Q r₁ p c).time ≤
      44 * (H + 1) ^ 2 * (d + 2) ^ H * gT V d +
      11 * (Q + 2) ^ 2 * (d + 2) ^ (Q + 1) * gT V d +
      (44 * r₁ + 10) * (d + 2) ^ (2 * r₁) * (gT V d) ^ 2 := by
  simp only [baseRowM, time_bind, time_pure, add_zero]
  have h1 := revRowM_time P H p c
  have h2 := reqRowM_time P Q p c
  have h3 := ballLM_time P r₁ p c
  omega

private theorem readRowM_time (P : DirectedProblem V d) (H Q r₁ : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) :
    (readRowM P H Q r₁ p c ℓ).time ≤
      2 * (44 * (H + 1) ^ 2 * (d + 2) ^ H * gT V d +
        11 * (Q + 2) ^ 2 * (d + 2) ^ (Q + 1) * gT V d +
        (44 * r₁ + 10) * (d + 2) ^ (2 * r₁) * (gT V d) ^ 2) + 3 * gT V d + 3 := by
  simp only [readRowM, time_bind]
  have hA := baseRowM_time P H Q r₁ p c
  have ht := targetM_time P p c ℓ
  have hfl : ∀ X Y : List (List (List V)),
      (flatMapL (fun l => (pure l : TimeM (List (List (List V))))) [X, Y]).time = 3 := by
    intro X Y; rw [flatMapL_time]; simp
  cases (targetM P p c ℓ).val with
  | none =>
    simp only [time_bind, time_pure, hfl]
    omega
  | some x =>
    simp only [time_bind, hfl]
    have hD := baseRowM_time P H Q r₁ (some c) x
    omega

private theorem kOfM_val (tp : TabParams) (n : ℕ) (q : ℚ) : (kOfM tp n q).val = kOf tp n q := rfl

private theorem kOf_and_kOfM_time (tp : TabParams) (n : ℕ) (q : ℚ) :
    kOf tp n q ≤ (11 * tp.X + tp.Cv + 1) * (n + sizeQ q + 2) ∧
      (kOfM tp n q).time ≤ 9 * ((tp.X + tp.Cv + 11) * (n + sizeQ q + 2)) ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ x, x = n + sizeQ q + 2 := ⟨_, rfl⟩
  have hN2 : 2 ≤ N := by omega
  have hsn : Nat.size n ≤ n := size_le_self n
  have hs_nq : sizeQ (n : ℚ) ≤ N := by rw [sizeQ_natCast]; omega
  have hs_a : sizeQ (2 * (n : ℚ)) ≤ N + 3 := by
    have := sizeQ_mul_le 2 (n : ℚ); rw [sizeQ_two] at this; omega
  have hs_b : sizeQ (2 * (n : ℚ) + 2) ≤ 2 * N + 13 := by
    have := sizeQ_add_le (2 * (n : ℚ)) 2; rw [sizeQ_two] at this; omega
  have hs_r : sizeQ ((2 * (n : ℚ) + 2) / q) ≤ 3 * N + 13 := by
    have := sizeQ_div_le (2 * (n : ℚ) + 2) q; omega
  obtain ⟨m, hm⟩ : ∃ x, x = ⌈(2 * (n : ℚ) + 2) / q⌉₊ := ⟨_, rfl⟩
  have hs_m : Nat.size m ≤ 3 * N + 14 := by rw [hm]; exact (size_ceil_le _).trans (by omega)
  obtain ⟨l, hl⟩ : ∃ x, x = Nat.clog 2 m := ⟨_, rfl⟩
  have hl_le : l ≤ 3 * N + 14 := by rw [hl]; exact (clog_le_size m).trans hs_m
  have hs_l : Nat.size l ≤ 3 * N + 14 := (size_le_self l).trans hl_le
  have hs_l1 : Nat.size (l + 1) ≤ 3 * N + 15 := (size_le_self (l + 1)).trans (by omega)
  have hs_X : Nat.size tp.X ≤ tp.X := size_le_self tp.X
  have hs_Cv : Nat.size tp.Cv ≤ tp.Cv := size_le_self tp.Cv
  have hs_xl : Nat.size (tp.X * (l + 1)) ≤ tp.X + 3 * N + 15 :=
    (size_mul_le tp.X (l + 1)).trans (by omega)
  have hs1 : Nat.size 1 = 1 := size_one
  obtain ⟨B, hB⟩ : ∃ x, x = (tp.X + tp.Cv + 11) * N := ⟨_, rfl⟩
  have hBle : tp.X + tp.Cv + 3 * N + 16 ≤ B := by
    rw [hB]
    have h1 : tp.X + tp.Cv ≤ (tp.X + tp.Cv) * N := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : 3 * N + 16 ≤ 11 * N := by omega
    have e : (tp.X + tp.Cv + 11) * N = (tp.X + tp.Cv) * N + 11 * N := by ring
    omega
  have hB_sq : B ≤ B ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left B (by omega)
  rw [← hN]
  constructor
  · unfold kOf
    rw [← hm, ← hl]
    have h1 : tp.X * (l + 1) ≤ tp.X * (11 * N) := Nat.mul_le_mul_left tp.X (by omega)
    have h2 : tp.Cv ≤ tp.Cv * N := Nat.le_mul_of_pos_right tp.Cv (by omega)
    have e1 : tp.X * (11 * N) = 11 * tp.X * N := by ring
    have e2 : (11 * tp.X + tp.Cv + 1) * N = 11 * tp.X * N + tp.Cv * N + N := by ring
    omega
  · rw [← hB]
    simp only [kOfM, castQ, mulQ, addQ, divQ, ceilQ, clog2, addN, mulN, sizeN,
      time_bind, time_charge, val_charge, sizeQ_two]
    rw [← hm, ← hl]
    have t1 : Nat.size n + 1 ≤ B ^ 2 := (by omega : Nat.size n + 1 ≤ B).trans hB_sq
    have t2 : (3 + sizeQ (n : ℚ) + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have t3 : (sizeQ (2 * (n : ℚ)) + 3 + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have t4 : (sizeQ (2 * (n : ℚ) + 2) + sizeQ q + 1) ^ 2 ≤ B ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have t5 : (sizeQ ((2 * (n : ℚ) + 2) / q) + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have t6 : (Nat.size m + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have t7 : Nat.size l + Nat.size 1 + 1 ≤ B ^ 2 :=
      (by omega : Nat.size l + Nat.size 1 + 1 ≤ B).trans hB_sq
    have t8 : (Nat.size tp.X + Nat.size (l + 1) + 1) ^ 2 ≤ B ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have t9 : Nat.size (tp.X * (l + 1)) + Nat.size tp.Cv + 1 ≤ B ^ 2 :=
      (by omega : Nat.size (tp.X * (l + 1)) + Nat.size tp.Cv + 1 ≤ B).trans hB_sq
    linarith only [t1, t2, t3, t4, t5, t6, t7, t8, t9]

end ReadAndK

/-! ## Node `tabRowM_time` -/

section TM

variable {d : ℕ}

/-- **TM-TIME (rows)**: `exp(O(L))` for fixed `d, tp` (`MSATabNodes.lean:154`). -/
theorem tabRowM_time_proof (tp : TabParams) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (q : ℚ)
      (p : Option V) (c : V) (ℓ : Letter d),
      (tabRowM tp P n q p c ℓ).time ≤
        (Fintype.card V + n + sizeQ q + 2) ^ C * (d + 2) ^ (C * kOf tp n q) := by
  obtain ⟨K0, hK0⟩ : ∃ x, x = 11 * tp.X + tp.Cv + 1 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ x, x = tp.CH + tp.CQ := ⟨_, rfl⟩
  obtain ⟨Mb, hMb⟩ : ∃ x, x = 44 * (tp.CH * K0 + 1) ^ 2 +
      11 * (d + 2) * (tp.CQ * K0 + 1) ^ 2 +
      (44 * tp.r₁ + 10) * (d + 2) ^ (2 * tp.r₁) := ⟨_, rfl⟩
  obtain ⟨Mr, hMr⟩ : ∃ x, x = 2 * Mb + 6 := ⟨_, rfl⟩
  obtain ⟨Mt, hMt⟩ : ∃ x, x = 9 * (tp.X + tp.Cv + 11) ^ 2 + (tp.CH + K0 + 1) ^ 2 +
      (tp.CQ + K0 + 1) ^ 2 + Mr + (tp.R + 2) +
      (44 * (tp.R + 1) + 10) * (d + 2) ^ (2 * (tp.R + 1)) + 3 +
      (d.factorial * (d + 2) + 1) + d.factorial * d * (Mr + 1) + 8 := ⟨_, rfl⟩
  refine ⟨Mt + 4 * d + 14 + E, ?_⟩
  intro V _ _ P n q p c ℓ
  obtain ⟨X, hX⟩ : ∃ x, x = Fintype.card V + n + sizeQ q + 2 := ⟨_, rfl⟩
  obtain ⟨k, hk_def⟩ : ∃ x, x = kOf tp n q := ⟨_, rfl⟩
  obtain ⟨H, hH_def⟩ : ∃ x, x = tp.CH * k := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ x, x = tp.CQ * k := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ x, x = X ^ (4 * d + 14) * (d + 2) ^ (E * k) := ⟨_, rfl⟩
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hd1 : 1 ≤ d + 2 := by omega
  have hpowEk : 1 ≤ (d + 2) ^ (E * k) := Nat.one_le_pow _ _ hd1
  have hpowH : (d + 2) ^ H ≤ (d + 2) ^ (E * k) := by
    rw [hH_def, hE]
    exact Nat.pow_le_pow_right hd1 (Nat.mul_le_mul_right k (Nat.le_add_right _ _))
  have hpowQ : (d + 2) ^ Q ≤ (d + 2) ^ (E * k) := by
    rw [hQ_def, hE]
    exact Nat.pow_le_pow_right hd1 (Nat.mul_le_mul_right k (Nat.le_add_left _ _))
  have hg : gT V d ≤ X ^ (2 * d + 6) := KEnum2.N.gT_le_pow V d X (by omega)
  have hg2 : (gT V d) ^ 2 ≤ X ^ (4 * d + 12) := by
    calc (gT V d) ^ 2 ≤ (X ^ (2 * d + 6)) ^ 2 := Nat.pow_le_pow_left hg 2
      _ = X ^ (4 * d + 12) := by rw [← pow_mul]; congr 1; ring
  have hX2g : X ^ 2 * gT V d ≤ X ^ (4 * d + 14) := by
    calc X ^ 2 * gT V d ≤ X ^ 2 * X ^ (2 * d + 6) := Nat.mul_le_mul_left _ hg
      _ = X ^ (2 * d + 8) := by rw [← pow_add]; congr 1; omega
      _ ≤ X ^ (4 * d + 14) := Nat.pow_le_pow_right hX1 (by omega)
  have hX2A : X ^ 2 ≤ A := by
    rw [hA_def]
    calc X ^ 2 ≤ X ^ (4 * d + 14) := Nat.pow_le_pow_right hX1 (by omega)
      _ ≤ X ^ (4 * d + 14) * (d + 2) ^ (E * k) := Nat.le_mul_of_pos_right _ hpowEk
  have hg2A : (gT V d) ^ 2 ≤ A := by
    rw [hA_def]
    calc (gT V d) ^ 2 ≤ X ^ (4 * d + 12) := hg2
      _ ≤ X ^ (4 * d + 14) := Nat.pow_le_pow_right hX1 (by omega)
      _ ≤ X ^ (4 * d + 14) * (d + 2) ^ (E * k) := Nat.le_mul_of_pos_right _ hpowEk
  have hgA : gT V d ≤ A := by
    have := KEnum2.four_le_gT V d
    exact (by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega) : gT V d ≤ (gT V d) ^ 2).trans hg2A
  have h1A : 1 ≤ A := (Nat.one_le_pow 2 X hX1).trans hX2A
  obtain ⟨hk_le, hkM_time⟩ := kOf_and_kOfM_time tp n q
  rw [← hK0, ← hk_def] at hk_le
  have hNX : n + sizeQ q + 2 ≤ X := by omega
  have hkX : k ≤ K0 * X := hk_le.trans (Nat.mul_le_mul_left K0 hNX)
  have hH1 : H + 1 ≤ (tp.CH * K0 + 1) * X := by
    have h1 : H ≤ tp.CH * K0 * X := by
      calc H = tp.CH * k := hH_def
        _ ≤ tp.CH * (K0 * X) := Nat.mul_le_mul_left _ hkX
        _ = tp.CH * K0 * X := (mul_assoc _ _ _).symm
    have e : (tp.CH * K0 + 1) * X = tp.CH * K0 * X + X := by ring
    omega
  have hQ2 : Q + 2 ≤ (tp.CQ * K0 + 1) * X := by
    have h1 : Q ≤ tp.CQ * K0 * X := by
      calc Q = tp.CQ * k := hQ_def
        _ ≤ tp.CQ * (K0 * X) := Nat.mul_le_mul_left _ hkX
        _ = tp.CQ * K0 * X := (mul_assoc _ _ _).symm
    have e : (tp.CQ * K0 + 1) * X = tp.CQ * K0 * X + X := by ring
    omega
  have hread : ∀ p' c' ℓ', (readRowM P H Q tp.r₁ p' c' ℓ').time ≤ Mr * A := by
    intro p' c' ℓ'
    have b1 : 44 * (H + 1) ^ 2 * (d + 2) ^ H * gT V d ≤ 44 * (tp.CH * K0 + 1) ^ 2 * A := by
      have hsq : (H + 1) ^ 2 ≤ (tp.CH * K0 + 1) ^ 2 * X ^ 2 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hH1 2
      calc 44 * (H + 1) ^ 2 * (d + 2) ^ H * gT V d
          = 44 * ((H + 1) ^ 2 * (d + 2) ^ H * gT V d) := by ring
        _ ≤ 44 * (((tp.CH * K0 + 1) ^ 2 * X ^ 2) * (d + 2) ^ (E * k) * gT V d) :=
            Nat.mul_le_mul_left 44 (Nat.mul_le_mul_right _ (Nat.mul_le_mul hsq hpowH))
        _ = 44 * (tp.CH * K0 + 1) ^ 2 * (X ^ 2 * gT V d) * (d + 2) ^ (E * k) := by ring
        _ ≤ 44 * (tp.CH * K0 + 1) ^ 2 * X ^ (4 * d + 14) * (d + 2) ^ (E * k) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX2g)
        _ = 44 * (tp.CH * K0 + 1) ^ 2 * A := by rw [hA_def, mul_assoc]
    have b2 : 11 * (Q + 2) ^ 2 * (d + 2) ^ (Q + 1) * gT V d ≤
        11 * (d + 2) * (tp.CQ * K0 + 1) ^ 2 * A := by
      have hsq : (Q + 2) ^ 2 ≤ (tp.CQ * K0 + 1) ^ 2 * X ^ 2 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hQ2 2
      rw [pow_succ' (d + 2) Q]
      calc 11 * (Q + 2) ^ 2 * ((d + 2) * (d + 2) ^ Q) * gT V d
          = 11 * (d + 2) * ((Q + 2) ^ 2 * (d + 2) ^ Q * gT V d) := by ring
        _ ≤ 11 * (d + 2) * (((tp.CQ * K0 + 1) ^ 2 * X ^ 2) * (d + 2) ^ (E * k) * gT V d) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hsq hpowQ))
        _ = 11 * (d + 2) * (tp.CQ * K0 + 1) ^ 2 * (X ^ 2 * gT V d) * (d + 2) ^ (E * k) := by ring
        _ ≤ 11 * (d + 2) * (tp.CQ * K0 + 1) ^ 2 * X ^ (4 * d + 14) * (d + 2) ^ (E * k) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX2g)
        _ = 11 * (d + 2) * (tp.CQ * K0 + 1) ^ 2 * A := by rw [hA_def, mul_assoc]
    have b3 : (44 * tp.r₁ + 10) * (d + 2) ^ (2 * tp.r₁) * (gT V d) ^ 2 ≤
        (44 * tp.r₁ + 10) * (d + 2) ^ (2 * tp.r₁) * A :=
      Nat.mul_le_mul_left _ hg2A
    have hbase : 44 * (H + 1) ^ 2 * (d + 2) ^ H * gT V d +
        11 * (Q + 2) ^ 2 * (d + 2) ^ (Q + 1) * gT V d +
        (44 * tp.r₁ + 10) * (d + 2) ^ (2 * tp.r₁) * (gT V d) ^ 2 ≤ Mb * A := by
      rw [hMb]; simp only [add_mul]
      linarith only [b1, b2, b3]
    have hr := readRowM_time P H Q tp.r₁ p' c' ℓ'
    rw [hMr]; simp only [add_mul]
    linarith only [hr, hbase, hgA, h1A]
  have htab : (tabRowM tp P n q p c ℓ).time ≤ Mt * A := by
    simp only [tabRowM, mulN, addN, sizeN, time_bind, time_charge, val_charge, kOfM_val,
      KEnum.lettersQM_val, KEnum.lettersQM_time]
    rw [← hk_def, ← hH_def, ← hQ_def]
    have hfl : ∀ a b c' d' e' f' : List (List (List V)),
        (flatMapL (fun l => (pure l : TimeM (List (List (List V)))))
          [a, b, c', d', e', f']).time = 7 := by
      intro a b c' d' e' f'; rw [flatMapL_time]; simp
    have t1 : (kOfM tp n q).time ≤ 9 * (tp.X + tp.Cv + 11) ^ 2 * A := by
      calc (kOfM tp n q).time
          ≤ 9 * ((tp.X + tp.Cv + 11) * (n + sizeQ q + 2)) ^ 2 := hkM_time
        _ ≤ 9 * ((tp.X + tp.Cv + 11) * X) ^ 2 :=
            Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hNX) 2)
        _ = 9 * (tp.X + tp.Cv + 11) ^ 2 * X ^ 2 := by ring
        _ ≤ 9 * (tp.X + tp.Cv + 11) ^ 2 * A := Nat.mul_le_mul_left _ hX2A
    have t2 : (Nat.size tp.CH + Nat.size k + 1) ^ 2 ≤ (tp.CH + K0 + 1) ^ 2 * A := by
      have h1 : Nat.size tp.CH + Nat.size k + 1 ≤ (tp.CH + K0 + 1) * X := by
        have hCH := size_le_self tp.CH
        have hk' := size_le_self k
        have hCHX : tp.CH ≤ tp.CH * X := Nat.le_mul_of_pos_right _ hX1
        have e : (tp.CH + K0 + 1) * X = tp.CH * X + K0 * X + X := by ring
        omega
      calc (Nat.size tp.CH + Nat.size k + 1) ^ 2 ≤ ((tp.CH + K0 + 1) * X) ^ 2 :=
            Nat.pow_le_pow_left h1 2
        _ = (tp.CH + K0 + 1) ^ 2 * X ^ 2 := by ring
        _ ≤ (tp.CH + K0 + 1) ^ 2 * A := Nat.mul_le_mul_left _ hX2A
    have t3 : (Nat.size tp.CQ + Nat.size k + 1) ^ 2 ≤ (tp.CQ + K0 + 1) ^ 2 * A := by
      have h1 : Nat.size tp.CQ + Nat.size k + 1 ≤ (tp.CQ + K0 + 1) * X := by
        have hCQ := size_le_self tp.CQ
        have hk' := size_le_self k
        have hCQX : tp.CQ ≤ tp.CQ * X := Nat.le_mul_of_pos_right _ hX1
        have e : (tp.CQ + K0 + 1) * X = tp.CQ * X + K0 * X + X := by ring
        omega
      calc (Nat.size tp.CQ + Nat.size k + 1) ^ 2 ≤ ((tp.CQ + K0 + 1) * X) ^ 2 :=
            Nat.pow_le_pow_left h1 2
        _ = (tp.CQ + K0 + 1) ^ 2 * X ^ 2 := by ring
        _ ≤ (tp.CQ + K0 + 1) ^ 2 * A := Nat.mul_le_mul_left _ hX2A
    have t4 : (readRowM P H Q tp.r₁ p c ℓ).time ≤ Mr * A := hread p c ℓ
    have t5 : Nat.size tp.R + Nat.size 1 + 1 ≤ (tp.R + 2) * A := by
      have h1 : Nat.size tp.R + Nat.size 1 + 1 ≤ tp.R + 2 := by
        have := size_le_self tp.R; have := size_one; omega
      exact h1.trans (Nat.le_mul_of_pos_right _ h1A)
    have t6 : (ballLM P (tp.R + 1) p c).time ≤
        (44 * (tp.R + 1) + 10) * (d + 2) ^ (2 * (tp.R + 1)) * A :=
      (ballLM_time P (tp.R + 1) p c).trans (Nat.mul_le_mul_left _ hg2A)
    have t7 : (targetM P p c ℓ).time ≤ 3 * A :=
      (targetM_time P p c ℓ).trans (Nat.mul_le_mul_left 3 hgA)
    have t8 : d.factorial * (d + 2) + 1 ≤ (d.factorial * (d + 2) + 1) * A :=
      Nat.le_mul_of_pos_right _ h1A
    cases (targetM P p c ℓ).val with
    | none =>
      simp only [time_bind, hfl]
      have hfm := flatMapL_time_le
        (fun _ : Letter d =>
          (pure [[[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]]] :
            TimeM (List (List (List V)))))
        (c := 0) (fun _ => le_rfl) (KEnum.lettersQ d)
      rw [KEnum.length_lettersQ] at hfm
      have h1 : d.factorial * d * 1 ≤ d.factorial * d * (Mr + 1) * A :=
        (Nat.mul_le_mul_left _ (by omega : 1 ≤ Mr + 1)).trans (Nat.le_mul_of_pos_right _ h1A)
      rw [hMt]; simp only [add_mul]
      linarith only [t1, t2, t3, t4, t5, t6, t7, t8, hfm, h1, h1A]
    | some u =>
      simp only [time_bind, hfl]
      have hfm := flatMapL_time_le (fun lt => readRowM P H Q tp.r₁ (some c) u lt)
        (c := Mr * A) (fun lt => hread (some c) u lt) (KEnum.lettersQ d)
      rw [KEnum.length_lettersQ] at hfm
      have h1 : Mr * A + 1 ≤ (Mr + 1) * A := by
        have e : (Mr + 1) * A = Mr * A + A := by ring
        omega
      have h2 : d.factorial * d * (Mr * A + 1) ≤ d.factorial * d * (Mr + 1) * A := by
        calc d.factorial * d * (Mr * A + 1) ≤ d.factorial * d * ((Mr + 1) * A) :=
              Nat.mul_le_mul_left _ h1
          _ = d.factorial * d * (Mr + 1) * A := (mul_assoc _ _ _).symm
      rw [hMt]; simp only [add_mul]
      linarith only [t1, t2, t3, t4, t5, t6, t7, t8, hfm, h2, h1A]
  have hM : Mt ≤ X ^ Mt := KEnum2.N.le_pow_self hX2 Mt
  rw [← hX, ← hk_def]
  calc (tabRowM tp P n q p c ℓ).time
      ≤ Mt * A := htab
    _ ≤ X ^ Mt * (X ^ (4 * d + 14) * (d + 2) ^ (E * k)) := by
        rw [hA_def]; exact Nat.mul_le_mul_right _ hM
    _ = X ^ (Mt + 4 * d + 14) * (d + 2) ^ (E * k) := by rw [← mul_assoc, ← pow_add, ← add_assoc]
    _ ≤ X ^ (Mt + 4 * d + 14 + E) * (d + 2) ^ ((Mt + 4 * d + 14 + E) * k) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hX1 (by omega))
          (Nat.pow_le_pow_right hd1 (Nat.mul_le_mul_right k (by omega)))

end TM

end CritFPTAS.MSATab
