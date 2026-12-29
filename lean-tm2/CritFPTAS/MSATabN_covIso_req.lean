import CritFPTAS.MSATabDefs

/-! Node TC-4b `covIso_req` (`MSATabNodes.lean:98`), proof: dart-by-dart length-preserving
relabelling of port strings along the decode walk (`AHReqTable.lean:440`, `MSATabDefs.lean:77`). -/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSATab

open Finset

variable {V : Type} [DecidableEq V] {d : ℕ}

private theorem mem_revPort_iff (P : DirectedProblem V d) (p : Option V) (x y : V) :
    y ∈ revPort P p x ↔ p = some y ∧ P.GS.Adj x y := by
  unfold revPort
  cases p with
  | none => simp
  | some z =>
    dsimp only
    split_ifs with h
    · simp only [List.mem_singleton, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨rfl, h.2.2, h.1, h.2.1⟩
      · rintro ⟨rfl, -⟩
        rfl
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨h1, hadj⟩
      obtain rfl := Option.some.inj h1
      exact h ⟨hadj.2.1, hadj.2.2, hadj.1⟩

private theorem mem_slotPorts_iff (P : DirectedProblem V d) (p : Option V) (x y : V) :
    y ∈ slotPorts P p x ↔ x ∈ P.S ∧ y ∈ P.S ∧ ∃ j : Fin d, P.slots x p j = some y := by
  unfold slotPorts
  split_ifs with hx
  · simp only [List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, hj⟩
      cases hs : P.slots x p j with
      | none => simp [hs] at hj
      | some u =>
        rw [hs] at hj
        dsimp only at hj
        split_ifs at hj with hu
        · simp only [List.mem_singleton] at hj
          subst hj
          exact ⟨hx, hu, j, hs⟩
        · simp at hj
    · rintro ⟨-, hy, j, hj⟩
      exact ⟨j, by simp [hj, hy]⟩
  · simp [hx]

private theorem mem_portsC_adj (P : DirectedProblem V d) (p : Option V) (x y : V)
    (hy : y ∈ portsC P p x) : P.GS.Adj x y := by
  unfold portsC at hy
  rcases List.mem_append.1 hy with h | h
  · exact ((mem_revPort_iff P p x y).1 h).2
  · obtain ⟨hxS, hyS, j, hj⟩ := (mem_slotPorts_iff P p x y).1 h
    exact ⟨(P.slot_adj x p j y hj).1, hxS, hyS⟩

private theorem mem_portsC_iff_of_covCtx (P : DirectedProblem V d) {p : Option V} {x : V}
    (h : CovCtx P p x) (y : V) : y ∈ portsC P p x ↔ P.GS.Adj x y := by
  refine ⟨mem_portsC_adj P p x y, fun hadj => ?_⟩
  obtain ⟨hG, hxS, hyS⟩ := hadj
  unfold portsC
  rw [List.mem_append]
  by_cases hp : p = some y
  · exact Or.inl ((mem_revPort_iff P p x y).2 ⟨hp, hG, hxS, hyS⟩)
  · obtain ⟨j, hj⟩ := P.slot_cover x p y hyS hG hp h.2.1 (fun z hz => (h.2.2 z hz).2)
    exact Or.inr ((mem_slotPorts_iff P p x y).2 ⟨hxS, hyS, j, hj⟩)

private theorem nodup_portsC (P : DirectedProblem V d) (p : Option V) (x : V) :
    (portsC P p x).Nodup := by
  unfold portsC
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · unfold revPort
    cases p with
    | none => simp
    | some z => dsimp only; split_ifs <;> simp
  · unfold slotPorts
    split_ifs with hx
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ => ?_, (List.nodup_finRange d).imp fun {j₁ j₂} hne => ?_⟩
      · cases P.slots x p j with
        | none => simp
        | some u => dsimp only; split_ifs <;> simp
      · intro u hu₁ hu₂
        dsimp only at hu₁ hu₂
        cases hs₁ : P.slots x p j₁ with
        | none => simp [hs₁] at hu₁
        | some u₁ =>
          rw [hs₁] at hu₁
          dsimp only at hu₁
          split_ifs at hu₁ with h₁
          · simp only [List.mem_singleton] at hu₁
            subst hu₁
            cases hs₂ : P.slots x p j₂ with
            | none => simp [hs₂] at hu₂
            | some u₂ =>
              rw [hs₂] at hu₂
              dsimp only at hu₂
              split_ifs at hu₂ with h₂
              · simp only [List.mem_singleton] at hu₂
                subst hu₂
                exact hne (P.slot_inj x p j₁ j₂ _ hs₁ hs₂)
              · simp at hu₂
          · simp at hu₁
    · simp
  · intro a ha b hb hab
    subst hab
    have hp : p = some a := ((mem_revPort_iff P p x a).1 ha).1
    obtain ⟨-, -, j, hj⟩ := (mem_slotPorts_iff P p x a).1 hb
    exact (P.slot_adj x p j a hj).2 hp

private theorem covCtx_of_GS_adj (P : DirectedProblem V d) {x y : V} (h : P.GS.Adj x y) :
    CovCtx P (some x) y := by
  refine ⟨h.2.2, fun h0 => absurd h0 (by simp), fun z hz => ?_⟩
  obtain rfl := Option.some.inj hz
  exact ⟨h.2.1, h.1.symm⟩

private def listIndexEquiv {A B : List V} (hA : A.Nodup) (hB : B.Nodup)
    (hmem : ∀ y, y ∈ A ↔ y ∈ B) (hle : B.length ≤ d + 1) :
    Fin (d + 2) ≃ Fin (d + 2) where
  toFun j :=
    if hj : (j : ℕ) < A.length then
      ⟨B.idxOf A[j.val],
        lt_of_lt_of_le (List.idxOf_lt_length_of_mem ((hmem _).1 (List.getElem_mem hj))) (by omega)⟩
    else j
  invFun k :=
    if hk : (k : ℕ) < B.length then
      have hlen : A.length = B.length := ((List.perm_ext_iff_of_nodup hA hB).2 hmem).length_eq
      ⟨A.idxOf B[k.val],
        lt_of_lt_of_le (List.idxOf_lt_length_of_mem ((hmem _).2 (List.getElem_mem hk))) (by omega)⟩
    else k
  left_inv j := by
    have hlen : A.length = B.length := ((List.perm_ext_iff_of_nodup hA hB).2 hmem).length_eq
    by_cases hj : (j : ℕ) < A.length
    · have hidx : B.idxOf A[j.val] < B.length :=
        List.idxOf_lt_length_of_mem ((hmem _).1 (List.getElem_mem hj))
      simp only [hj, ↓reduceDIte, hidx]
      ext
      simp only [List.getElem_idxOf hidx, hA.idxOf_getElem]
    · have hnk : ¬ (j : ℕ) < B.length := by omega
      simp only [hj, hnk, ↓reduceDIte]
  right_inv k := by
    have hlen : A.length = B.length := ((List.perm_ext_iff_of_nodup hA hB).2 hmem).length_eq
    by_cases hk : (k : ℕ) < B.length
    · have hidx : A.idxOf B[k.val] < A.length :=
        List.idxOf_lt_length_of_mem ((hmem _).2 (List.getElem_mem hk))
      simp only [hk, ↓reduceDIte, hidx]
      ext
      simp only [List.getElem_idxOf hidx, hB.idxOf_getElem]
    · have hnj : ¬ (k : ℕ) < A.length := by omega
      simp only [hk, hnj, ↓reduceDIte]

private theorem listIndexEquiv_eq_sep {A B : List V} (hA : A.Nodup) (hB : B.Nodup)
    (hmem : ∀ y, y ∈ A ↔ y ∈ B) (hle : B.length ≤ d + 1) (j : Fin (d + 2)) :
    ((listIndexEquiv (d := d) hA hB hmem hle j : ℕ) = d + 1) ↔ ((j : ℕ) = d + 1) := by
  have hlen : A.length = B.length := ((List.perm_ext_iff_of_nodup hA hB).2 hmem).length_eq
  simp only [listIndexEquiv, Equiv.coe_fn_mk]
  split_ifs with hj
  · have hidx : B.idxOf A[j.val] < B.length :=
      List.idxOf_lt_length_of_mem ((hmem _).1 (List.getElem_mem hj))
    dsimp only
    constructor <;> intro h <;> omega
  · rfl

private theorem listIndexEquiv_getElem? {A B : List V} (hA : A.Nodup) (hB : B.Nodup)
    (hmem : ∀ y, y ∈ A ↔ y ∈ B) (hle : B.length ≤ d + 1) (j : Fin (d + 2)) :
    B[(listIndexEquiv (d := d) hA hB hmem hle j : ℕ)]? = A[(j : ℕ)]? := by
  have hlen : A.length = B.length := ((List.perm_ext_iff_of_nodup hA hB).2 hmem).length_eq
  simp only [listIndexEquiv, Equiv.coe_fn_mk]
  split_ifs with hj
  · have hidx : B.idxOf A[j.val] < B.length :=
      List.idxOf_lt_length_of_mem ((hmem _).1 (List.getElem_mem hj))
    rw [List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx, List.getElem?_eq_getElem hj]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

variable [Fintype V]

open Classical in
private noncomputable def portEquiv (P : DirectedProblem V d) (q : Option V) (x : V) :
    Fin (d + 2) ≃ Fin (d + 2) :=
  if h : CovCtx P q x then
    listIndexEquiv (d := d) (nodup_portsC P q x) (Finset.nodup_toList _)
      (fun y => by
        rw [mem_portsC_iff_of_covCtx P h, Finset.mem_toList, SimpleGraph.mem_neighborFinset])
      (by
        rw [Finset.length_toList, SimpleGraph.card_neighborFinset_eq_degree]
        exact P.GS_degree_le x)
  else Equiv.refl _

private theorem portEquiv_eq_sep (P : DirectedProblem V d) {q : Option V} {x : V}
    (h : CovCtx P q x) (j : Fin (d + 2)) :
    ((portEquiv P q x j : ℕ) = d + 1) ↔ ((j : ℕ) = d + 1) := by
  unfold portEquiv
  rw [dif_pos h]
  exact listIndexEquiv_eq_sep _ _ _ _ j

private theorem portEquiv_portNbr (P : DirectedProblem V d) {q : Option V} {x : V}
    (h : CovCtx P q x) (j : Fin (d + 2)) :
    AH.portNbr P x (portEquiv P q x j : ℕ) = (portsC P q x)[(j : ℕ)]? := by
  unfold portEquiv AH.portNbr
  rw [dif_pos h]
  exact listIndexEquiv_getElem? _ _ _ _ j

private theorem portEquiv_symm_eq_sep (P : DirectedProblem V d) {q : Option V} {x : V}
    (h : CovCtx P q x) (j' : Fin (d + 2)) :
    (((portEquiv P q x).symm j' : ℕ) = d + 1) ↔ ((j' : ℕ) = d + 1) := by
  have := portEquiv_eq_sep P h ((portEquiv P q x).symm j')
  simpa using this.symm

private theorem portEquiv_symm_portsC (P : DirectedProblem V d) {q : Option V} {x : V}
    (h : CovCtx P q x) (j' : Fin (d + 2)) :
    (portsC P q x)[((portEquiv P q x).symm j' : ℕ)]? = AH.portNbr P x (j' : ℕ) := by
  have := portEquiv_portNbr P h ((portEquiv P q x).symm j')
  simpa using this.symm

private noncomputable def relabelFrom (P : DirectedProblem V d) (u : V) (p₀ : Option V) :
    Option V → V → List (Fin (d + 2)) → List (Fin (d + 2))
  | _, _, [] => []
  | q, x, j :: σ =>
    let j' := portEquiv P q x j
    if (j : ℕ) = d + 1 then
      j' :: relabelFrom P u p₀ p₀ u σ
    else
      match (portsC P q x)[(j : ℕ)]? with
      | some y => j' :: relabelFrom P u p₀ (some x) y σ
      | none => j' :: relabelFrom P u p₀ q x σ

private noncomputable def unrelabelFrom (P : DirectedProblem V d) (u : V) (p₀ : Option V) :
    Option V → V → List (Fin (d + 2)) → List (Fin (d + 2))
  | _, _, [] => []
  | q, x, j' :: σ' =>
    let j := (portEquiv P q x).symm j'
    if (j' : ℕ) = d + 1 then
      j :: unrelabelFrom P u p₀ p₀ u σ'
    else
      match AH.portNbr P x (j' : ℕ) with
      | some y => j :: unrelabelFrom P u p₀ (some x) y σ'
      | none => j :: unrelabelFrom P u p₀ q x σ'

private theorem length_relabelFrom (P : DirectedProblem V d) (u : V) (p₀ : Option V) :
    ∀ (σ : List (Fin (d + 2))) (q : Option V) (x : V),
      (relabelFrom P u p₀ q x σ).length = σ.length
  | [], _, _ => rfl
  | j :: σ, q, x => by
    simp only [relabelFrom]
    split_ifs
    · simp [length_relabelFrom P u p₀ σ]
    · cases (portsC P q x)[(j : ℕ)]? <;> simp [length_relabelFrom P u p₀ σ]

private theorem length_unrelabelFrom (P : DirectedProblem V d) (u : V) (p₀ : Option V) :
    ∀ (σ' : List (Fin (d + 2))) (q : Option V) (x : V),
      (unrelabelFrom P u p₀ q x σ').length = σ'.length
  | [], _, _ => rfl
  | j' :: σ', q, x => by
    simp only [unrelabelFrom]
    split_ifs
    · simp [length_unrelabelFrom P u p₀ σ']
    · cases AH.portNbr P x (j' : ℕ) <;> simp [length_unrelabelFrom P u p₀ σ']

private theorem unrelabelFrom_relabelFrom (P : DirectedProblem V d) {p₀ : Option V} {u : V}
    (h₀ : CovCtx P p₀ u) :
    ∀ (σ : List (Fin (d + 2))) (q : Option V) (x : V), CovCtx P q x →
      unrelabelFrom P u p₀ q x (relabelFrom P u p₀ q x σ) = σ
  | [], _, _, _ => rfl
  | j :: σ, q, x, hqx => by
    have hsep := portEquiv_eq_sep P hqx j
    have hnbr := portEquiv_portNbr P hqx j
    simp only [relabelFrom]
    by_cases hj : (j : ℕ) = d + 1
    · have hj' : (portEquiv P q x j : ℕ) = d + 1 := hsep.2 hj
      simp only [hj, ↓reduceIte, unrelabelFrom, hj', Equiv.symm_apply_apply]
      rw [unrelabelFrom_relabelFrom P h₀ σ p₀ u h₀]
    · have hj' : (portEquiv P q x j : ℕ) ≠ d + 1 := mt hsep.1 hj
      simp only [hj, ↓reduceIte]
      cases hport : (portsC P q x)[(j : ℕ)]? with
      | none =>
        have hport' : AH.portNbr P x (portEquiv P q x j : ℕ) = none := hnbr.trans hport
        simp only [unrelabelFrom, hj', ↓reduceIte, hport', Equiv.symm_apply_apply]
        rw [unrelabelFrom_relabelFrom P h₀ σ q x hqx]
      | some y =>
        have hport' : AH.portNbr P x (portEquiv P q x j : ℕ) = some y := hnbr.trans hport
        have hy : CovCtx P (some x) y :=
          covCtx_of_GS_adj P (mem_portsC_adj P q x y (List.mem_of_getElem? hport))
        simp only [unrelabelFrom, hj', ↓reduceIte, hport', Equiv.symm_apply_apply]
        rw [unrelabelFrom_relabelFrom P h₀ σ (some x) y hy]

private theorem relabelFrom_unrelabelFrom (P : DirectedProblem V d) {p₀ : Option V} {u : V}
    (h₀ : CovCtx P p₀ u) :
    ∀ (σ' : List (Fin (d + 2))) (q : Option V) (x : V), CovCtx P q x →
      relabelFrom P u p₀ q x (unrelabelFrom P u p₀ q x σ') = σ'
  | [], _, _, _ => rfl
  | j' :: σ', q, x, hqx => by
    have hsep := portEquiv_symm_eq_sep P hqx j'
    have hnbr := portEquiv_symm_portsC P hqx j'
    simp only [unrelabelFrom]
    by_cases hj' : (j' : ℕ) = d + 1
    · have hj : ((portEquiv P q x).symm j' : ℕ) = d + 1 := hsep.2 hj'
      simp only [hj', ↓reduceIte, relabelFrom, hj, Equiv.apply_symm_apply]
      rw [relabelFrom_unrelabelFrom P h₀ σ' p₀ u h₀]
    · have hj : ((portEquiv P q x).symm j' : ℕ) ≠ d + 1 := mt hsep.1 hj'
      simp only [hj', ↓reduceIte]
      cases hport : AH.portNbr P x (j' : ℕ) with
      | none =>
        have hport' : (portsC P q x)[((portEquiv P q x).symm j' : ℕ)]? = none := hnbr.trans hport
        simp only [relabelFrom, hj, ↓reduceIte, hport', Equiv.apply_symm_apply]
        rw [relabelFrom_unrelabelFrom P h₀ σ' q x hqx]
      | some y =>
        have hport' : (portsC P q x)[((portEquiv P q x).symm j' : ℕ)]? = some y := hnbr.trans hport
        have hadj : P.GS.Adj x y := by
          have := List.mem_of_getElem? hport
          rwa [Finset.mem_toList, SimpleGraph.mem_neighborFinset] at this
        have hy : CovCtx P (some x) y := covCtx_of_GS_adj P hadj
        simp only [relabelFrom, hj, ↓reduceIte, hport', Equiv.apply_symm_apply]
        rw [relabelFrom_unrelabelFrom P h₀ σ' (some x) y hy]

private theorem decodeFrom_relabelFrom (P : DirectedProblem V d) {p₀ : Option V} {u : V}
    (h₀ : CovCtx P p₀ u) :
    ∀ (σ : List (Fin (d + 2))) (q : Option V) (x : V), CovCtx P q x →
      AH.decodeFrom P u x (relabelFrom P u p₀ q x σ) = decodeFromC P u p₀ q x σ
  | [], _, _, _ => rfl
  | j :: σ, q, x, hqx => by
    have hsep := portEquiv_eq_sep P hqx j
    have hnbr := portEquiv_portNbr P hqx j
    simp only [relabelFrom, decodeFromC]
    by_cases hj : (j : ℕ) = d + 1
    · have hj' : (portEquiv P q x j : ℕ) = d + 1 := hsep.2 hj
      simp only [hj, ↓reduceIte, AH.decodeFrom, hj']
      exact decodeFrom_relabelFrom P h₀ σ p₀ u h₀
    · have hj' : (portEquiv P q x j : ℕ) ≠ d + 1 := mt hsep.1 hj
      simp only [hj, ↓reduceIte]
      cases hport : (portsC P q x)[(j : ℕ)]? with
      | none =>
        have hport' : AH.portNbr P x (portEquiv P q x j : ℕ) = none := hnbr.trans hport
        simp only [AH.decodeFrom, hj', ↓reduceIte, hport']
        exact decodeFrom_relabelFrom P h₀ σ q x hqx
      | some y =>
        have hport' : AH.portNbr P x (portEquiv P q x j : ℕ) = some y := hnbr.trans hport
        have hy : CovCtx P (some x) y :=
          covCtx_of_GS_adj P (mem_portsC_adj P q x y (List.mem_of_getElem? hport))
        simp only [AH.decodeFrom, hj', ↓reduceIte, hport']
        exact congrArg (y :: ·) (decodeFrom_relabelFrom P h₀ σ (some x) y hy)

private noncomputable def relabelFn (P : DirectedProblem V d) (p₀ : Option V) (u : V) {n : ℕ}
    (f : Fin n → Fin (d + 2)) : Fin n → Fin (d + 2) :=
  fun i => (relabelFrom P u p₀ p₀ u (List.ofFn f))[i.val]'(by
    rw [length_relabelFrom, List.length_ofFn]; exact i.isLt)

private noncomputable def unrelabelFn (P : DirectedProblem V d) (p₀ : Option V) (u : V) {n : ℕ}
    (f : Fin n → Fin (d + 2)) : Fin n → Fin (d + 2) :=
  fun i => (unrelabelFrom P u p₀ p₀ u (List.ofFn f))[i.val]'(by
    rw [length_unrelabelFrom, List.length_ofFn]; exact i.isLt)

private theorem ofFn_relabelFn (P : DirectedProblem V d) (p₀ : Option V) (u : V) {n : ℕ}
    (f : Fin n → Fin (d + 2)) :
    List.ofFn (relabelFn P p₀ u f) = relabelFrom P u p₀ p₀ u (List.ofFn f) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · rw [List.length_ofFn, length_relabelFrom, List.length_ofFn]
  · simp [relabelFn]

private theorem ofFn_unrelabelFn (P : DirectedProblem V d) (p₀ : Option V) (u : V) {n : ℕ}
    (f : Fin n → Fin (d + 2)) :
    List.ofFn (unrelabelFn P p₀ u f) = unrelabelFrom P u p₀ p₀ u (List.ofFn f) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · rw [List.length_ofFn, length_unrelabelFrom, List.length_ofFn]
  · simp [unrelabelFn]

private noncomputable def relabelLabEquiv (P : DirectedProblem V d) {p₀ : Option V} {u : V}
    (h₀ : CovCtx P p₀ u) (Q : ℕ) : AH.ReqLab Q d ≃ AH.ReqLab Q d where
  toFun x := ⟨x.1, relabelFn P p₀ u x.2⟩
  invFun x := ⟨x.1, unrelabelFn P p₀ u x.2⟩
  left_inv x := by
    obtain ⟨q, f⟩ := x
    refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    simp only [unrelabelFn, ofFn_relabelFn, unrelabelFrom_relabelFrom P h₀ _ p₀ u h₀,
      List.getElem_ofFn]
  right_inv x := by
    obtain ⟨q, f⟩ := x
    refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    simp only [relabelFn, ofFn_unrelabelFn, relabelFrom_unrelabelFrom P h₀ _ p₀ u h₀,
      List.getElem_ofFn]

/-- **TC-4b (REQ-LIVE).** -/
theorem covIso_req_proof (P : DirectedProblem V d) (B Q : ℕ) :
    CovIso P (AH.reqTable P B Q) (reqTableC P B Q) := by
  refine ⟨Equiv.refl _, fun t p c ℓ hc i => ?_⟩
  let Φ : AH.ReqLab Q d ≃ AH.ReqLab Q d := relabelLabEquiv P hc Q
  let addr : AH.ReqLab Q d → List V := fun x =>
    if (x.1 : ℕ) = 0 then [] else AH.decode P c (List.ofFn x.2)
  let addrC : AH.ReqLab Q d → List V := fun x =>
    if (x.1 : ℕ) = 0 then [] else decodeC P p c (List.ofFn x.2)
  have haddr : ∀ x : AH.ReqLab Q d, addr (Φ x) = addrC x := by
    intro x
    show (if (x.1 : ℕ) = 0 then [] else AH.decode P c (List.ofFn (relabelFn P p c x.2))) =
      if (x.1 : ℕ) = 0 then [] else decodeC P p c (List.ofFn x.2)
    split_ifs
    · rfl
    · rw [ofFn_relabelFn, AH.decode, decodeC, decodeFrom_relabelFrom P hc _ p c hc]
  have hsupp : (reqTableC P B Q).supp i t p c ℓ = (AH.reqTable P B Q).supp i t p c ℓ := by
    change Finset.univ.image addrC = Finset.univ.image addr
    ext T
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ => ⟨Φ x, (haddr x).trans hx⟩,
      fun ⟨y, hy⟩ => ⟨Φ.symm y, (haddr (Φ.symm y)).symm.trans (by rw [Φ.apply_symm_apply]; exact hy)⟩⟩
  have hlaw : ∀ T : List V,
      (reqTableC P B Q).law i t p c ℓ T = (AH.reqTable P B Q).law i t p c ℓ T := by
    intro T
    change ∑ x ∈ Finset.univ.filter (fun x => addrC x = T), AH.reqLabLaw d B Q x =
      ∑ y ∈ Finset.univ.filter (fun y => addr y = T), AH.reqLabLaw d B Q y
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_equiv Φ _ _ fun x => by
      rw [haddr x]
      rfl
  refine ⟨id, ?_, fun T _ => ⟨hlaw T, List.Perm.refl T⟩⟩
  rw [hsupp]
  exact Set.bijOn_id _

end CritFPTAS.MSATab
