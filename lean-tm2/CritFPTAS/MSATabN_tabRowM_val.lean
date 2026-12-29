import CritFPTAS.MSATabMirror

/-! Node `tabRowM_val` (`MSATabNodes.lean:140`), proof. -/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSATab

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL flatMapL_val dedupL_val foldlL_val anyL_eqC_val)
open CritFPTAS.EngA (slotM_val memSM_val adjGM_val)
open CritFPTAS.MSA (TabParams)

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

private theorem revPortM_val (P : DirectedProblem V d) (p : Option V) (x : V) :
    (revPortM P p x).val = revPort P p x := by
  cases p with
  | none => rfl
  | some y =>
    simp only [revPortM, revPort, val_bind, memSM_val, adjGM_val]
    by_cases h1 : x ∈ P.S <;> by_cases h2 : y ∈ P.S <;> by_cases h3 : P.G.Adj x y <;>
      simp [h1, h2, h3]

private theorem slotPortsM_val (P : DirectedProblem V d) (p : Option V) (x : V) :
    (slotPortsM P p x).val = slotPorts P p x := by
  unfold slotPortsM slotPorts
  by_cases hx : x ∈ P.S
  · simp only [val_bind, memSM_val, hx, decide_true, ↓reduceIte, mapL_val, val_pure,
      List.map_id', flatMapL_val]
    congr 1
    funext j
    simp only [slotM_val]
    cases P.slots x p j with
    | none => rfl
    | some u => by_cases hu : u ∈ P.S <;> simp [hu]
  · simp [hx]

private theorem portsCM_val (P : DirectedProblem V d) (p : Option V) (x : V) :
    (portsCM P p x).val = portsC P p x := by
  simp only [portsCM, portsC, val_bind, revPortM_val, slotPortsM_val]
  cases p with
  | none => rfl
  | some y =>
    unfold revPort
    by_cases h : x ∈ P.S ∧ y ∈ P.S ∧ P.G.Adj x y <;> simp [h]

private theorem portAtM_val (P : DirectedProblem V d) (q : Option V) (x : V) (j : ℕ) :
    (portAtM P q x j).val = (portsC P q x)[j]? := by
  simp only [portAtM, getL, val_bind, portsCM_val, mapL_val, val_pure, val_charge,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (portsC P q x)[j]? <;> rfl

private theorem decodeFromCM_val (P : DirectedProblem V d) (u : V) (p₀ : Option V) :
    ∀ (q : Option V) (x : V) (σ : List (Fin (d + 2))),
      (decodeFromCM P u p₀ q x σ).val = decodeFromC P u p₀ q x σ
  | _, _, [] => rfl
  | q, x, j :: σ => by
    simp only [decodeFromCM, decodeFromC, addN, val_bind, val_charge, eqN_val]
    by_cases hj : j.val = d + 1
    · simp only [hj, decide_true, ↓reduceIte]
      exact decodeFromCM_val P u p₀ p₀ u σ
    · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte, val_bind, portAtM_val]
      cases (portsC P q x)[j.val]? with
      | none => exact decodeFromCM_val P u p₀ q x σ
      | some y =>
        simp only [val_bind, val_pure]
        rw [decodeFromCM_val P u p₀ (some x) y σ]

private theorem decodeCM_val (P : DirectedProblem V d) (p : Option V) (u : V)
    (σ : List (Fin (d + 2))) :
    (decodeCM P p u σ).val = decodeC P p u σ := by
  simp only [decodeCM, decodeC, val_bind, decodeFromCM_val, val_pure]

private theorem strLM_val (d : ℕ) :
    ∀ q : ℕ, (strLM d q).val = (funsL (List.finRange (d + 2)) q).map List.ofFn
  | 0 => rfl
  | q + 1 => by
    simp only [strLM, funsL, val_bind, strLM_val d q, mapL_val, val_pure, List.map_id',
      flatMapL_val, List.map_flatMap, List.map_map]
    congr 1
    funext a
    congr 1
    funext f
    simp [Function.comp, List.ofFn_succ]

private theorem reqAddrM_val (P : DirectedProblem V d) (p : Option V) (c : V) (q : ℕ)
    (σ : List (Fin (d + 2))) :
    (reqAddrM P p c q σ).val = if q = 0 then [] else decodeC P p c σ := by
  simp only [reqAddrM, val_bind, eqN_val]
  by_cases hq : q = 0 <;> simp [hq, decodeCM_val]

private theorem pathStepM_val (P : DirectedProblem V d) (L : List (List V × (Option V × V))) :
    (pathStepM P L).val = pathStep P L := by
  simp only [pathStepM, pathStep, flatMapL_val]
  congr 1
  funext e
  simp only [val_bind, portsCM_val, flatMapL_val]
  congr 1
  funext y
  simp only [anyL_eqC_val]
  by_cases h : y ∈ e.1 <;> simp [h]

private theorem pathsIterM_val (P : DirectedProblem V d) (p : Option V) (u : V) :
    ∀ b : ℕ, (pathsIterM P p u b).val = pathsIter P p u b
  | 0 => rfl
  | b + 1 => by
    simp only [pathsIterM, pathsIter, val_bind, pathsIterM_val P p u b, pathStepM_val]

private theorem revLM_val (l : List V) : (revLM l).val = l.reverse := by
  have h : ∀ (l acc : List V), l.foldl (fun acc a => a :: acc) acc = l.reverse ++ acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons a l ih => intro acc; simp [ih]
  rw [revLM, foldlL_val _ (fun acc a => a :: acc) (fun _ _ => rfl), h, List.append_nil]

private theorem simplePathsCM_val (P : DirectedProblem V d) (p : Option V) (u : V) (b : ℕ) :
    (simplePathsCM P p u b).val = simplePathsC P p u b := by
  simp only [simplePathsCM, simplePathsC, val_bind, pathsIterM_val, mapL_val, revLM_val]

private theorem lensM_val (H : ℕ) : (lensM H).val = List.range' 1 H := by
  simp only [lensM, addN, mapL_val, val_charge]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_range', Fin.val_cast, Nat.one_mul]
  omega

private theorem dartRevM_val (P : DirectedProblem V d) (x : Option V × V) :
    (dartRevM P x).val = ContactAsm.dartRev P x := by
  unfold dartRevM ContactAsm.dartRev
  cases x.1 with
  | none => rfl
  | some y =>
    simp only [val_bind, memSM_val, adjGM_val]
    by_cases h : y ∈ P.S ∧ P.G.Adj x.2 y <;> simp [h]

private theorem ballStepM_val (P : DirectedProblem V d) (L : List (Option V × V)) :
    (ballStepM P L).val = ContactAsm.ballStep P L := by
  simp only [ballStepM, ContactAsm.ballStep, mulN, addN, val_bind, val_charge, flatMapL_val,
    KEnum2.dartSuccM_val, dartRevM_val, val_pure, dedupL_val, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append]

private theorem ballIterM_val (P : DirectedProblem V d) :
    ∀ (r : ℕ) (L : List (Option V × V)), (ballIterM P r L).val = ContactAsm.ballIter P r L
  | 0, _ => rfl
  | r + 1, L => by
    simp only [ballIterM, ContactAsm.ballIter, val_bind, ballStepM_val, ballIterM_val P r]

private theorem ballLM_val (P : DirectedProblem V d) (r : ℕ) (p : Option V) (c : V) :
    (ballLM P r p c).val = ContactAsm.ballL P r p c := by
  unfold ballLM ContactAsm.ballL
  by_cases hc : c ∈ P.S
  · simp only [val_bind, memSM_val, hc, decide_true, ↓reduceIte, ballIterM_val, mapL_val, val_pure,
      dedupL_val]
  · simp [hc]

private theorem targetM_val_dummy (P : DirectedProblem V d) (p : Option V) (c : V) (ℓ : Letter d) :
    (targetM P p c ℓ).val = AH.dummyTarget P p c ℓ := by
  unfold targetM AH.dummyTarget
  simp only [val_bind, slotM_val]
  cases P.slots c p (ℓ.1 ℓ.2) with
  | none => rfl
  | some x =>
    simp only [val_bind, memSM_val]
    by_cases h : c ∈ P.S ∧ x ∈ P.S <;> simp [h]

private theorem targetM_val_shift (P : DirectedProblem V d) (p : Option V) (c : V) (ℓ : Letter d) :
    (targetM P p c ℓ).val = P.shiftTarget p c ℓ :=
  targetM_val_dummy P p c ℓ

private theorem ofFn_seAppend {𝔗₁ 𝔗₂ : PublicTable V d}
    (s₁ : KEnum.SuppEnum 𝔗₁) (s₂ : KEnum.SuppEnum 𝔗₂)
    (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
    (List.ofFn fun i => (ContactAsm.seAppend s₁ s₂).L i t p c ℓ) =
      (List.ofFn fun i => s₁.L i t p c ℓ) ++ (List.ofFn fun j => s₂.L j t p c ℓ) := by
  change (List.ofFn fun i : Fin (𝔗₁.k + 𝔗₂.k) => (ContactAsm.seAppend s₁ s₂).L i t p c ℓ) = _
  have h : (fun i : Fin (𝔗₁.k + 𝔗₂.k) => (ContactAsm.seAppend s₁ s₂).L i t p c ℓ) =
      Fin.append (fun i => s₁.L i t p c ℓ) (fun j => s₂.L j t p c ℓ) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [ContactAsm.seAppend]
  rw [h, List.ofFn_fin_append]

private theorem ofFn_fin1 {α : Type} (f : Fin 1 → α) : List.ofFn f = [f 0] := by
  simp [List.ofFn_succ]

private theorem ofFn_seRev (P : DirectedProblem V d) (H : ℕ) (κ c₀ : ℚ) (t : ℕ)
    (p : Option V) (c : V) (ℓ : Letter d) :
    (List.ofFn fun i => (seRev P H κ c₀).L i t p c ℓ) = [(revRowM P H p c).val] := by
  change (List.ofFn fun i : Fin 1 => (seRev P H κ c₀).L i t p c ℓ) = _
  rw [ofFn_fin1]
  simp only [revRowM, val_bind, lensM_val, flatMapL_val, simplePathsCM_val, val_pure, seRev]

private theorem ofFn_seReq (P : DirectedProblem V d) (B Q : ℕ) (t : ℕ)
    (p : Option V) (c : V) (ℓ : Letter d) :
    (List.ofFn fun i => (seReq P B Q).L i t p c ℓ) = [(reqRowM P Q p c).val] := by
  change (List.ofFn fun i : Fin 1 => (seReq P B Q).L i t p c ℓ) = _
  rw [ofFn_fin1]
  simp only [reqRowM, addN, val_bind, val_charge, mapL_val, val_pure, List.map_id', flatMapL_val,
    strLM_val, reqAddrM_val, seReq, reqLabsL, List.map_flatMap, List.map_map]
  rfl

private theorem ofFn_seBall (P : DirectedProblem V d) (r t : ℕ)
    (p : Option V) (c : V) (ℓ : Letter d) :
    (List.ofFn fun i => (ContactAsm.seBall P r).L i t p c ℓ) = [[(ballLM P r p c).val]] := by
  change (List.ofFn fun i : Fin 1 => (ContactAsm.seBall P r).L i t p c ℓ) = _
  rw [ofFn_fin1]
  simp only [ballLM_val, ContactAsm.seBall]

private theorem baseRowM_val (P : DirectedProblem V d) (H : ℕ) (κ c₀ : ℚ) (B Q r₁ t : ℕ)
    (p : Option V) (c : V) (ℓ : Letter d) :
    (baseRowM P H Q r₁ p c).val =
      List.ofFn fun i => (seReadBase P H κ c₀ B Q r₁).L i t p c ℓ := by
  dsimp only [readBaseC, seReadBase]
  simp only [ofFn_seAppend, ofFn_seRev, ofFn_seReq, ofFn_seBall, baseRowM, val_bind, val_pure,
    List.cons_append, List.nil_append]

private theorem readRowM_val (P : DirectedProblem V d) (H : ℕ) (κ c₀ : ℚ) (B Q r₁ t : ℕ)
    (p : Option V) (c : V) (ℓ : Letter d) :
    (readRowM P H Q r₁ p c ℓ).val =
      List.ofFn fun i => (seRead P H κ c₀ B Q r₁).L i t p c ℓ := by
  dsimp only [readTableC, seRead]
  rw [ofFn_seAppend]
  simp only [readRowM, val_bind, targetM_val_dummy]
  cases h : AH.dummyTarget P p c ℓ with
  | some x =>
    simp only [val_bind, flatMapL_val, val_pure, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, seDummy, h, baseRowM_val P H κ c₀ B Q r₁ t p c ℓ,
      baseRowM_val P H κ c₀ B Q r₁ (t + 1) (some c) x ℓ]
    rfl
  | none =>
    simp only [val_bind, flatMapL_val, val_pure, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, seDummy, h, baseRowM_val P H κ c₀ B Q r₁ t p c ℓ]
    rfl

private theorem ofFn_letterOfC (d : ℕ) : List.ofFn (letterOfC d) = KEnum.lettersQ d := by
  have h : ∀ {m : ℕ} (l : List (Letter d)) (hl : l.length = m),
      List.ofFn (fun i : Fin m => l.get (Fin.cast hl.symm i)) = l := by
    rintro _ l rfl
    exact List.ofFn_get l
  exact h (KEnum.lettersQ d) (lettersQ_length_nL d)

private theorem finProdFinEquiv_symm_mk {m n : ℕ} (a : Fin m) (b : Fin n)
    (h : a.val * n + b.val < m * n) :
    finProdFinEquiv.symm ⟨a.val * n + b.val, h⟩ = (a, b) := by
  have heq : finProdFinEquiv (a, b) = ⟨a.val * n + b.val, h⟩ := by
    ext
    dsimp [finProdFinEquiv]
    ring
  rw [← heq, Equiv.symm_apply_apply]

private theorem ofFn_seShift (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (s : KEnum.SuppEnum 𝔗) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
    (List.ofFn fun i => (seShift P s).L i t p c ℓ) =
      (KEnum.lettersQ d).flatMap fun lt =>
        match P.shiftTarget p c ℓ with
        | some u => List.ofFn fun j => s.L j (t + 1) (some c) u lt
        | none => List.ofFn fun _ : Fin 𝔗.k => [[]] := by
  have hfm : ∀ {α β : Type} (l : List α) (f : α → List β), l.flatMap f = (l.map f).flatten := by
    intro α β l f
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  change (List.ofFn fun i : Fin (nL d * 𝔗.k) => (seShift P s).L i t p c ℓ) = _
  rw [List.ofFn_mul, hfm, ← ofFn_letterOfC d, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext a
  cases h : P.shiftTarget p c ℓ with
  | none =>
    simp [seShift, h]
  | some u =>
    apply congrArg List.ofFn
    funext b
    simp only [seShift, h, finProdFinEquiv_symm_mk]

private theorem kOfM_val (tp : TabParams) (n : ℕ) (q : ℚ) : (kOfM tp n q).val = kOf tp n q := rfl

end Helpers

section TM

variable {d : ℕ}

/-- **TM-VAL.** The rows of `tabRowM` are the enumeration lists of `tabQ` (at every level `t`). -/
theorem tabRowM_val_proof (tp : TabParams) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ) (q : ℚ) (t : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) :
    (tabRowM tp P n q p c ℓ).val = List.ofFn fun i => (tabQ tp V P Dp n q t).enum.L i t p c ℓ := by
  have hA0 : (readRowM P (tp.CH * kOf tp n q) (tp.CQ * kOf tp n q) tp.r₁ p c ℓ).val =
      List.ofFn fun i =>
        (seRead P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁).L i t p c ℓ :=
    readRowM_val P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁ t p c ℓ
  dsimp only [tabQ, uadaTableC, seUada]
  simp only [ofFn_seAppend, ofFn_seBall, ofFn_seShift]
  rw [← hA0]
  simp only [tabRowM, mulN, addN, val_bind, val_charge, kOfM_val, KEnum.lettersQM_val,
    targetM_val_shift]
  cases h : P.shiftTarget p c ℓ with
  | some u =>
    simp only [val_bind, flatMapL_val, val_pure, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
    have hSh : ∀ lt : Letter d,
        (readRowM P (tp.CH * kOf tp n q) (tp.CQ * kOf tp n q) tp.r₁ (some c) u lt).val =
          List.ofFn fun j =>
            (seRead P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁).L
              j (t + 1) (some c) u lt :=
      fun lt => readRowM_val P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁
        (t + 1) (some c) u lt
    simp_rw [hSh]
  | none =>
    simp only [val_bind, flatMapL_val, val_pure, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
    have h12 : ([[[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]], [[]]] :
        List (List (List V))) =
        List.ofFn fun _ :
          Fin (readTableC P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁).k =>
          [[]] := rfl
    simp_rw [h12]

end TM

end CritFPTAS.MSATab
