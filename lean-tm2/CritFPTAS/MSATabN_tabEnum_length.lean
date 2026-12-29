import CritFPTAS.MSATabDefs

/-! Node `tabEnum_length` (`MSATabNodes.lean:171`), proof. -/

namespace CritFPTAS.MSATab

open CritFPTAS.AH (dummyTarget)
open CritFPTAS.KEnum (SuppEnum)
open CritFPTAS.ContactAsm (seBall seAppend)
open CritFPTAS.MSA (TabParams)

section Helpers

private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (M : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ M) :
    (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [Nat.succ_mul]
    omega

private theorem sum_map_le_sum_map {α : Type} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem sum_finRange_pow_le {r : ℕ} (hr : 2 ≤ r) :
    ∀ Q : ℕ, ((List.finRange (Q + 1)).map fun q : Fin (Q + 1) => r ^ (q : ℕ)).sum ≤ 2 * r ^ Q
  | 0 => by simp
  | Q + 1 => by
    rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map,
      List.map_singleton, List.sum_singleton]
    have ih := sum_finRange_pow_le hr Q
    have h1 : 2 * r ^ Q ≤ r ^ (Q + 1) := by
      calc 2 * r ^ Q ≤ r * r ^ Q := Nat.mul_le_mul_right _ hr
        _ = r ^ (Q + 1) := by rw [pow_succ, mul_comm]
    simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last] at *
    omega

private theorem sum_range'_pow_le {r : ℕ} (hr : 2 ≤ r) :
    ∀ H : ℕ, 1 + ((List.range' 1 H).map (r ^ ·)).sum ≤ 2 * r ^ H
  | 0 => by simp
  | H + 1 => by
    rw [List.range'_concat, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have ih := sum_range'_pow_le hr H
    have h1 : 2 * r ^ H ≤ r ^ (H + 1) := by
      calc 2 * r ^ H ≤ r * r ^ H := Nat.mul_le_mul_right _ hr
        _ = r ^ (H + 1) := by rw [pow_succ, mul_comm]
    have hidx : 1 + 1 * H = H + 1 := by omega
    rw [hidx]
    omega

private theorem length_funsL_le {α : Type} (xs : List α) :
    ∀ q : ℕ, (funsL xs q).length ≤ xs.length ^ q
  | 0 => by simp [funsL]
  | q + 1 => by
    simp only [funsL]
    refine (length_flatMap_le xs _ (xs.length ^ q) fun _ _ => ?_).trans ?_
    · rw [List.length_map]
      exact length_funsL_le xs q
    · rw [pow_succ, mul_comm]

private theorem length_revPort_le {V : Type} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (p : Option V) (x : V) :
    (revPort P p x).length ≤ 1 := by
  unfold revPort
  cases p with
  | none => simp
  | some y => dsimp only; split_ifs <;> simp

private theorem length_slotPorts_le {V : Type} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (p : Option V) (x : V) :
    (slotPorts P p x).length ≤ d := by
  unfold slotPorts
  split_ifs with hx
  · calc ((List.finRange d).flatMap fun j =>
            match P.slots x p j with
            | none => []
            | some u => if u ∈ P.S then [u] else []).length
        ≤ (List.finRange d).length * 1 := by
          refine length_flatMap_le _ _ 1 fun j _ => ?_
          cases P.slots x p j with
          | none => simp
          | some u => dsimp only; split_ifs <;> simp
      _ = d := by simp
  · simp

private theorem length_portsC_le {V : Type} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (p : Option V) (x : V) :
    (portsC P p x).length ≤ d + 2 := by
  unfold portsC
  rw [List.length_append]
  have h1 := length_revPort_le P p x
  have h2 := length_slotPorts_le P p x
  omega

private theorem length_pathStep_le {V : Type} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (L : List (List V × (Option V × V))) :
    (pathStep P L).length ≤ L.length * (d + 2) := by
  unfold pathStep
  refine length_flatMap_le L _ (d + 2) fun e _ => ?_
  calc ((portsC P e.2.1 e.2.2).flatMap fun y =>
          if y ∈ e.1 then [] else [(y :: e.1, (some e.2.2, y))]).length
      ≤ (portsC P e.2.1 e.2.2).length * 1 := by
        refine length_flatMap_le _ _ 1 fun y _ => ?_
        split_ifs <;> simp
    _ = (portsC P e.2.1 e.2.2).length := Nat.mul_one _
    _ ≤ d + 2 := length_portsC_le P e.2.1 e.2.2

private theorem length_pathsIter_le {V : Type} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (p : Option V) (u : V) :
    ∀ b : ℕ, (pathsIter P p u b).length ≤ (d + 2) ^ b
  | 0 => by simp [pathsIter]
  | b + 1 => by
    simp only [pathsIter]
    calc (pathStep P (pathsIter P p u b)).length
        ≤ (pathsIter P p u b).length * (d + 2) := length_pathStep_le P _
      _ ≤ (d + 2) ^ b * (d + 2) := Nat.mul_le_mul_right _ (length_pathsIter_le P p u b)
      _ = (d + 2) ^ (b + 1) := by rw [pow_succ]

private theorem length_simplePathsC_le {V : Type} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (p : Option V) (u : V) (b : ℕ) :
    (simplePathsC P p u b).length ≤ (d + 2) ^ b := by
  simp only [simplePathsC, List.length_map]
  exact length_pathsIter_le P p u b

private theorem length_seReq_le {V : Type} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (B Q : ℕ) (i : Fin (reqTableC P B Q).k) (t : ℕ)
    (p : Option V) (c : V) (ℓ : Letter d) :
    ((seReq P B Q).L i t p c ℓ).length ≤ 2 * (d + 2) ^ Q := by
  simp only [seReq, reqLabsL, List.length_map, List.length_flatMap]
  calc ((List.finRange (Q + 1)).map fun q : Fin (Q + 1) =>
          (funsL (List.finRange (d + 2)) (q : ℕ)).length).sum
      ≤ ((List.finRange (Q + 1)).map fun q : Fin (Q + 1) => (d + 2) ^ (q : ℕ)).sum := by
        refine sum_map_le_sum_map _ _ _ fun q _ => ?_
        simpa [List.length_finRange] using length_funsL_le (List.finRange (d + 2)) (q : ℕ)
    _ ≤ 2 * (d + 2) ^ Q := sum_finRange_pow_le (by omega) Q

private theorem length_seRev_le {V : Type} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (H : ℕ) (κ c₀ : ℚ) (i : Fin (revTableC P H κ c₀).k) (t : ℕ)
    (p : Option V) (u : V) (ℓ : Letter d) :
    ((seRev P H κ c₀).L i t p u ℓ).length ≤ 2 * (d + 2) ^ H := by
  simp only [seRev, List.length_cons, List.length_flatMap]
  calc ((List.range' 1 H).map fun b => (simplePathsC P p u b).length).sum + 1
      = 1 + ((List.range' 1 H).map fun b => (simplePathsC P p u b).length).sum := Nat.add_comm _ _
    _ ≤ 1 + ((List.range' 1 H).map fun b => (d + 2) ^ b).sum :=
        Nat.add_le_add_left (sum_map_le_sum_map _ _ _ fun b _ => length_simplePathsC_le P p u b) 1
    _ ≤ 2 * (d + 2) ^ H := sum_range'_pow_le (by omega) H

private theorem length_seAppend_le {V : Type} [DecidableEq V] {d : ℕ}
    {𝔗₁ 𝔗₂ : PublicTable V d} {s₁ : SuppEnum 𝔗₁} {s₂ : SuppEnum 𝔗₂} {M : ℕ}
    (h₁ : ∀ i t p c ℓ, (s₁.L i t p c ℓ).length ≤ M)
    (h₂ : ∀ i t p c ℓ, (s₂.L i t p c ℓ).length ≤ M) :
    ∀ i t p c ℓ, ((seAppend s₁ s₂).L i t p c ℓ).length ≤ M := by
  intro i
  refine Fin.addCases (fun j t p c ℓ => ?_) (fun j t p c ℓ => ?_) i
  · simpa [seAppend] using h₁ j t p c ℓ
  · simpa [seAppend] using h₂ j t p c ℓ

private theorem length_seDummy_le {V : Type} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {𝔗 : PublicTable V d} {s : SuppEnum 𝔗} {M : ℕ}
    (hM : 1 ≤ M) (h : ∀ i t p c ℓ, (s.L i t p c ℓ).length ≤ M) :
    ∀ i t p c ℓ, ((seDummy P s).L i t p c ℓ).length ≤ M := by
  intro i t p c ℓ
  simp only [seDummy]
  cases dummyTarget P p c ℓ with
  | none => simpa using hM
  | some x => exact h i (t + 1) (some c) x ℓ

private theorem length_seShift_le {V : Type} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {𝔗 : PublicTable V d} {s : SuppEnum 𝔗} {M : ℕ}
    (hM : 1 ≤ M) (h : ∀ i t p c ℓ, (s.L i t p c ℓ).length ≤ M) :
    ∀ i t p c ℓ, ((seShift P s).L i t p c ℓ).length ≤ M := by
  intro i t p c ℓ
  simp only [seShift]
  cases P.shiftTarget p c ℓ with
  | none => simpa using hM
  | some u => exact h _ _ _ _ _

private theorem length_seBall_le {V : Type} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (r : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∀ i t p c ℓ, ((seBall P r).L i t p c ℓ).length ≤ M := by
  intro i t p c ℓ
  simpa [seBall] using hM

end Helpers

section TM

variable {d : ℕ}

/-- Proof of node `tabEnum_length` (`MSATabNodes.lean:171`). -/
theorem tabEnum_length_proof (tp : TabParams) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
      (n : ℕ) (q : ℚ) (t : ℕ) (i : Fin (tabQ tp V P Dp n q t).tab.k) (p : Option V) (c : V)
      (ℓ : Letter d),
      ((tabQ tp V P Dp n q t).enum.L i t p c ℓ).length ≤ C * (d + 2) ^ (C * kOf tp n q) := by
  refine ⟨max 2 (max tp.CH tp.CQ), fun V _ _ P Dp n q t i p c ℓ => ?_⟩
  set C : ℕ := max 2 (max tp.CH tp.CQ)
  set k : ℕ := kOf tp n q
  set M : ℕ := C * (d + 2) ^ (C * k)
  have h2C : 2 ≤ C := le_max_left _ _
  have hCH : tp.CH ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCQ : tp.CQ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hpow1 : 1 ≤ (d + 2) ^ (C * k) := Nat.one_le_pow _ _ (by omega)
  have hM1 : 1 ≤ M := by
    calc 1 ≤ 2 * 1 := by omega
      _ ≤ C * (d + 2) ^ (C * k) := Nat.mul_le_mul h2C hpow1
  have hRev : ∀ j τ p' u' ℓ',
      ((seRev P (tp.CH * k) tp.κ tp.c).L j τ p' u' ℓ').length ≤ M := fun j τ p' u' ℓ' =>
    (length_seRev_le P (tp.CH * k) tp.κ tp.c j τ p' u' ℓ').trans
      (Nat.mul_le_mul h2C (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right k hCH)))
  have hReq : ∀ j τ p' u' ℓ',
      ((seReq P tp.B (tp.CQ * k)).L j τ p' u' ℓ').length ≤ M := fun j τ p' u' ℓ' =>
    (length_seReq_le P tp.B (tp.CQ * k) j τ p' u' ℓ').trans
      (Nat.mul_le_mul h2C (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right k hCQ)))
  have hBall : ∀ r j τ p' u' ℓ', ((seBall P r).L j τ p' u' ℓ').length ≤ M :=
    fun r => length_seBall_le P r hM1
  have hBase : ∀ j τ p' u' ℓ',
      ((seReadBase P (tp.CH * k) tp.κ tp.c tp.B (tp.CQ * k) tp.r₁).L j τ p' u' ℓ').length ≤ M :=
    length_seAppend_le
      (length_seAppend_le
        (length_seAppend_le
          (length_seAppend_le
            (length_seAppend_le hRev hReq) hReq) hReq) hReq) (hBall tp.r₁)
  have hRead : ∀ j τ p' u' ℓ',
      ((seRead P (tp.CH * k) tp.κ tp.c tp.B (tp.CQ * k) tp.r₁).L j τ p' u' ℓ').length ≤ M :=
    length_seAppend_le hBase (length_seDummy_le P hM1 hBase)
  have hUada : ∀ j τ p' u' ℓ',
      ((seUada P (fun _ => seRead P (tp.CH * k) tp.κ tp.c tp.B (tp.CQ * k) tp.r₁) tp.R t).L
        j τ p' u' ℓ').length ≤ M :=
    length_seAppend_le
      (length_seAppend_le hRead (hBall (tp.R + 1)))
      (length_seAppend_le
        (length_seAppend_le
          (length_seAppend_le hRead (length_seShift_le P hM1 hRead))
          (hBall (tp.R + 1)))
        (hBall (tp.R + 1)))
  exact hUada i t p c ℓ

end TM

end CritFPTAS.MSATab
