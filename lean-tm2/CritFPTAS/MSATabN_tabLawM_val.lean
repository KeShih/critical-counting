import CritFPTAS.MSATabMirror

/-! Node `tabLawM_val` (`MSATabNodes.lean:147`), proof. -/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSATab

open Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL flatMapL_val dedupL dedupL_val eqC eqC_val
  anyL anyL_val anyL_eqC_val foldlL foldlL_val findL findL_val)
open CritFPTAS.EngA (slotM_val memSM_val adjGM_val)
open CritFPTAS.MSA (TabParams)

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

private theorem addN_val (a b : ℕ) : (addN a b).val = a + b := rfl
private theorem subN_val (a b : ℕ) : (subN a b).val = a - b := rfl
private theorem mulN_val (a b : ℕ) : (mulN a b).val = a * b := rfl
private theorem castQ_val (n : ℕ) : (castQ n).val = (n : ℚ) := rfl
private theorem addQ_val (a b : ℚ) : (addQ a b).val = a + b := rfl
private theorem subQ_val (a b : ℚ) : (subQ a b).val = a - b := rfl
private theorem mulQ_val (a b : ℚ) : (mulQ a b).val = a * b := rfl
private theorem divQ_val (a b : ℚ) : (divQ a b).val = a / b := rfl
private theorem ceilQ_val (x : ℚ) : (ceilQ x).val = ⌈x⌉₊ := rfl
private theorem clog2_val (n : ℕ) : (clog2 n).val = Nat.clog 2 n := rfl
private theorem getL_val {α : Type} (l : List α) (i : ℕ) (a : α) :
    (getL l i a).val = l.getD i a := rfl
private theorem lengthL_val {α : Type} (l : List α) : (lengthL l).val = l.length := rfl

private theorem kOfM_val (tp : TabParams) (n : ℕ) (q : ℚ) :
    (kOfM tp n q).val = kOf tp n q := by
  unfold kOfM kOf
  rw [val_bind, castQ_val, val_bind, mulQ_val, val_bind, addQ_val, val_bind, divQ_val,
    val_bind, ceilQ_val, val_bind, clog2_val, val_bind, addN_val, val_bind, mulN_val, addN_val]

private theorem revPortM_val (P : DirectedProblem V d) (p : Option V) (x : V) :
    (revPortM P p x).val = revPort P p x := by
  cases p with
  | none => rfl
  | some y =>
    simp only [revPortM, revPort, val_bind, memSM_val, adjGM_val]
    by_cases hx : x ∈ P.S <;> by_cases hy : y ∈ P.S <;> by_cases ha : P.G.Adj x y <;>
      simp [hx, hy, ha]

private theorem slotPortsM_val (P : DirectedProblem V d) (p : Option V) (x : V) :
    (slotPortsM P p x).val = slotPorts P p x := by
  simp only [slotPortsM, slotPorts, val_bind, memSM_val]
  by_cases hx : x ∈ P.S
  · simp only [hx, decide_true, ↓reduceIte, val_bind, mapL_val, val_pure, List.map_id_fun', id_eq,
      flatMapL_val]
    congr 1; funext j
    simp only [slotM_val]
    cases P.slots x p j with
    | none => rfl
    | some u => by_cases hu : u ∈ P.S <;> simp [hu, memSM_val]
  · simp [hx]

private theorem portsCM_val (P : DirectedProblem V d) (p : Option V) (x : V) :
    (portsCM P p x).val = portsC P p x := by
  simp only [portsCM, portsC, val_bind, revPortM_val, slotPortsM_val]
  cases p with
  | none => rfl
  | some y =>
    simp only [revPort]
    split_ifs <;> rfl

private theorem getD_map_some {α : Type} (l : List α) (j : ℕ) :
    (l.map some).getD j none = l[j]? := by
  induction l generalizing j with
  | nil => cases j <;> rfl
  | cons a l ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

private theorem portAtM_val (P : DirectedProblem V d) (q : Option V) (x : V) (j : ℕ) :
    (portAtM P q x j).val = (portsC P q x)[j]? := by
  simp only [portAtM, val_bind, portsCM_val, mapL_val, val_pure, getL_val]
  exact getD_map_some (portsC P q x) j

private theorem decodeFromCM_val (P : DirectedProblem V d) (u : V) (p₀ : Option V) :
    ∀ (q : Option V) (x : V) (σ : List (Fin (d + 2))),
      (decodeFromCM P u p₀ q x σ).val = decodeFromC P u p₀ q x σ
  | _, _, [] => rfl
  | q, x, j :: σ => by
    simp only [decodeFromCM, decodeFromC, val_bind, addN_val, eqN_val]
    by_cases hsep : j.val = d + 1
    · simp only [hsep, decide_true, ↓reduceIte]
      exact decodeFromCM_val P u p₀ p₀ u σ
    · simp only [hsep, decide_false, Bool.false_eq_true, ↓reduceIte, val_bind, portAtM_val]
      cases (portsC P q x)[j.val]? with
      | none => exact decodeFromCM_val P u p₀ q x σ
      | some y =>
        simp only [val_bind, val_pure]
        rw [decodeFromCM_val P u p₀ (some x) y σ]

private theorem decodeCM_val (P : DirectedProblem V d) (p : Option V) (u : V)
    (σ : List (Fin (d + 2))) : (decodeCM P p u σ).val = decodeC P p u σ := by
  simp [decodeCM, decodeC, decodeFromCM_val]

private theorem listEqM_val (a T : List V) : (listEqM d a T).val = decide (a = T) := by
  induction a generalizing T with
  | nil => cases T <;> rfl
  | cons a as ih =>
    cases T with
    | nil => rfl
    | cons b bs =>
      simp only [listEqM, val_bind, val_pure, anyL_eqC_val, ih, List.mem_singleton]
      by_cases h1 : a = b <;> by_cases h2 : as = bs <;> simp [h1, h2]

private theorem strLM_val (d : ℕ) :
    ∀ q : ℕ, (strLM d q).val = (funsL (List.finRange (d + 2)) q).map List.ofFn
  | 0 => by simp [strLM, funsL]
  | q + 1 => by
    simp only [strLM, funsL, val_bind, strLM_val d q, mapL_val, val_pure, List.map_id_fun', id_eq,
      flatMapL_val, List.map_flatMap, List.map_map]
    congr 1; funext a
    congr 1; funext f
    simp [Function.comp, List.ofFn_succ]

private theorem nodup_funsL {α : Type} {xs : List α} (hxs : xs.Nodup) :
    ∀ q : ℕ, (funsL xs q).Nodup
  | 0 => by simp [funsL]
  | q + 1 => by
    simp only [funsL, List.nodup_flatMap]
    refine ⟨fun a _ => (nodup_funsL hxs q).map fun f g hfg => ?_, ?_⟩
    · funext i
      have := congrFun hfg i.succ
      simpa using this
    · refine hxs.imp fun {a b} hab => List.disjoint_left.2 fun x hx hy => ?_
      obtain ⟨f, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨g, _, hg⟩ := List.mem_map.1 hy
      have := congrFun hg 0
      simp at this
      exact hab this.symm

private theorem list_sum_map_eq_toFinset {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (g : α → ℚ) : (l.map g).sum = ∑ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hl.1), ih hl.2]

private theorem sum_funsL_finRange (d q : ℕ) (g : (Fin q → Fin (d + 2)) → ℚ) :
    ((funsL (List.finRange (d + 2)) q).map g).sum = ∑ f : Fin q → Fin (d + 2), g f := by
  rw [list_sum_map_eq_toFinset _ (nodup_funsL (List.nodup_finRange _) q)]
  congr 1
  ext f
  simp [mem_funsL (fun a => List.mem_finRange a) q f]

private theorem reqTerm_val (a2 bq : ℚ) (q : ℕ) :
    (do let x ← powQ a2 q; let y ← powQ bq q; divQ x y).val = a2 ^ q / bq ^ q := by
  simp only [val_bind, powQ_val, divQ_val]

private theorem reqMassM_val (d B Q : ℕ) : (reqMassM d B Q).val = AH.reqMass d B Q := by
  unfold reqMassM
  rw [val_bind, val_bind, val_bind, val_bind, mapL_val, castQ_val, addQ_val, castQ_val, sumL_val]
  simp only [addN_val, reqTerm_val, List.map_map, Function.comp_def]
  rw [← Fin.sum_univ_def, AH.reqMass]
  exact Fin.sum_univ_eq_sum_range (fun q => ((d : ℚ) + 2) ^ (q + 1) / (B : ℚ) ^ (q + 1)) Q

private theorem reqLabLawM_val (d B Q : ℕ) (x : AH.ReqLab Q d) :
    (reqLabLawM B (AH.reqMass d B Q) (x.1 : ℕ)).val = AH.reqLabLaw d B Q x := by
  simp only [reqLabLawM, AH.reqLabLaw, val_bind, ltQ_val, eqN_val]
  by_cases hg : AH.reqMass d B Q ≤ 1
  · have hlt : ¬ (1 < AH.reqMass d B Q) := not_lt.2 hg
    by_cases hz : (x.1 : ℕ) = 0 <;> simp [hg, hlt, hz, subQ_val, castQ_val, divQ_val, powQ_val]
  · have hlt : 1 < AH.reqMass d B Q := lt_of_not_ge hg
    by_cases hz : (x.1 : ℕ) = 0 <;> simp [hg, hlt, hz]

private theorem reqAddrM_val (P : DirectedProblem V d) (p : Option V) (c : V) (q : ℕ)
    (σ : List (Fin (d + 2))) :
    (reqAddrM P p c q σ).val = if q = 0 then [] else decodeC P p c σ := by
  simp only [reqAddrM, val_bind, eqN_val]
  by_cases h : q = 0 <;> simp [h, decodeCM_val]

private theorem reqLawM_val (P : DirectedProblem V d) (B Q : ℕ)
    (i : Fin (reqTableC P B Q).k) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    (reqLawM P B Q p c T).val = (reqTableC P B Q).law i t p c ℓ T := by
  unfold reqTableC at i ⊢
  simp only [reqLawM, val_bind, reqMassM_val, addN_val, mapL_val, val_pure,
    List.map_id_fun', id_eq, sumL_val, strLM_val, List.map_map, Function.comp_def,
    reqAddrM_val, listEqM_val]
  rw [← Fin.sum_univ_def]
  have hinner : ∀ q : Fin (Q + 1),
      ((funsL (List.finRange (d + 2)) q.val).map fun f =>
        (if decide ((if (q : ℕ) = 0 then [] else decodeC P p c (List.ofFn f)) = T) = true then
          reqLabLawM B (AH.reqMass d B Q) q.val else pure 0).val).sum =
      ∑ f : Fin q.val → Fin (d + 2),
        if (if (q : ℕ) = 0 then [] else decodeC P p c (List.ofFn f)) = T then
          AH.reqLabLaw d B Q ⟨q, f⟩ else 0 := by
    intro q
    rw [sum_funsL_finRange]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [decide_eq_true_eq]
    by_cases h : (if (q : ℕ) = 0 then [] else decodeC P p c (List.ofFn f)) = T
    · rw [if_pos h, if_pos h]
      exact reqLabLawM_val d B Q ⟨q, f⟩
    · rw [if_neg h, if_neg h]; rfl
  simp_rw [hinner]
  simp only [AH.LabeledTable.toPublic, reqLabeledC]
  rw [Finset.sum_filter, Fintype.sum_sigma]

private theorem pathStepM_val (P : DirectedProblem V d)
    (L : List (List V × (Option V × V))) : (pathStepM P L).val = pathStep P L := by
  simp only [pathStepM, pathStep, flatMapL_val]
  congr 1; funext e
  simp only [val_bind, portsCM_val, flatMapL_val]
  congr 1; funext y
  simp only [anyL_eqC_val]
  by_cases h : y ∈ e.1 <;> simp [h]

private theorem pathsIterM_val (P : DirectedProblem V d) (p : Option V) (u : V) :
    ∀ b : ℕ, (pathsIterM P p u b).val = pathsIter P p u b
  | 0 => rfl
  | b + 1 => by
    simp only [pathsIterM, pathsIter, val_bind, pathsIterM_val P p u b, pathStepM_val]

private theorem revLM_val (l : List V) : (revLM l).val = l.reverse := by
  rw [revLM, foldlL_val _ (fun acc a => a :: acc) (fun _ _ => rfl)]
  have h : ∀ (l acc : List V), l.foldl (fun acc a => a :: acc) acc = l.reverse ++ acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih => intro acc; simp [ih]
  rw [h l [], List.append_nil]

private theorem simplePathsCM_val (P : DirectedProblem V d) (p : Option V) (u : V) (b : ℕ) :
    (simplePathsCM P p u b).val = simplePathsC P p u b := by
  simp [simplePathsCM, simplePathsC, pathsIterM_val, revLM_val]

private theorem revWeightM_val (d : ℕ) (κ c : ℚ) (b : ℕ) :
    (revWeightM d κ c b).val = c * κ ^ b / (d : ℚ) ^ b := by
  simp [revWeightM, powQ_val, castQ_val, mulQ_val, divQ_val]

private theorem revMassM_val (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (p : Option V) (u : V) :
    (revMassM P H κ c p u).val = revMassG d (pathsC P) H κ c p u := by
  simp only [revMassM, lensM, val_bind, mapL_val, addN_val, sumL_val, simplePathsCM_val,
    mulN_val, dedupL_val, lengthL_val, castQ_val, revWeightM_val, mulQ_val, List.map_map]
  rw [← Fin.sum_univ_def]
  unfold revMassG
  refine Finset.sum_bij (fun j _ => j.val + 1)
    (fun j _ => Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    (fun j₁ _ j₂ _ h => Fin.ext (by omega))
    (fun b hb => ⟨⟨b - 1, by simp only [Finset.mem_Icc] at hb; omega⟩,
      Finset.mem_univ _, by simp only [Finset.mem_Icc] at hb; dsimp only; omega⟩)
    (fun j _ => ?_)
  dsimp only [Function.comp_def]
  have hcard : (simplePathsC P p u (j.val + 1)).dedup.length =
      (pathsC P p u (j.val + 1)).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
    congr 1
    ext x
    simp [pathsC]
  rw [hcard]

private theorem revLawM_val (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ)
    (i : Fin (revTableC P H κ c).k) (t : ℕ) (p : Option V) (u : V) (ℓ : Letter d) (T : List V) :
    (revLawM P H κ c p u T).val = (revTableC P H κ c).law i t p u ℓ T := by
  simp only [revLawM, revTableC, revTableG, revLawG, val_bind, revMassM_val, ltQ_val, listEqM_val]
  have hguard :
      (!decide (c < 0) && !decide (κ < 0) &&
        !decide (1 < revMassG d (pathsC P) H κ c p u)) =
      decide (revGuardG d (pathsC P) H κ c p u) := by
    unfold revGuardG
    by_cases hc : 0 ≤ c <;> by_cases hκ : 0 ≤ κ <;>
      by_cases hm : revMassG d (pathsC P) H κ c p u ≤ 1 <;>
      simp [hc, hκ, hm, not_lt.2, lt_of_not_ge]
  rw [hguard]
  by_cases hg : revGuardG d (pathsC P) H κ c p u
  · simp only [hg, decide_true, ↓reduceIte]
    by_cases hT : T = []
    · simp [hT, subQ_val]
    · have hT' : ¬ ([] = T) := fun h => hT h.symm
      simp only [hT, hT', decide_false, Bool.false_eq_true, ↓reduceIte, val_bind,
        flatMapL_val, simplePathsCM_val, findL_val, listEqM_val]
      set Ls := (lensM H).val.flatMap (simplePathsC P p u) with hLs
      have hmem : ∀ L, L ∈ Ls ↔ L ∈ (Finset.Icc 1 H).biUnion (pathsC P p u) := by
        intro L
        simp only [hLs, lensM, mapL_val, addN_val, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and, Finset.mem_biUnion, Finset.mem_Icc, pathsC,
          List.mem_toFinset]
        constructor
        · rintro ⟨_, ⟨j, rfl⟩, hL⟩
          exact ⟨j.val + 1, ⟨by omega, by omega⟩, hL⟩
        · rintro ⟨b, ⟨hb1, hb2⟩, hL⟩
          exact ⟨b, ⟨⟨b - 1, by omega⟩, by dsimp only; omega⟩, hL⟩
      cases hf : Ls.find? (fun L => decide (L = T)) with
      | some L =>
        have hLmem : L ∈ Ls := List.mem_of_find?_eq_some hf
        have hLeq : L = T := by
          have := List.find?_some hf
          simpa using this
        subst hLeq
        have hsupp : L ∈ revSuppG (pathsC P) H p u :=
          Finset.mem_insert_of_mem ((hmem L).1 hLmem)
        simp [hsupp, lengthL_val, subN_val, revWeightM_val]
      | none =>
        have hnot : T ∉ Ls := by
          intro hTL
          have := List.find?_eq_none.1 hf T hTL
          simp at this
        have hsupp : T ∉ revSuppG (pathsC P) H p u := by
          simp only [revSuppG, Finset.mem_insert, hT, false_or]
          exact fun h => hnot ((hmem T).2 h)
        simp [hsupp]
  · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hT : T = []
    · simp [hT]
    · have hT' : ¬ ([] = T) := fun h => hT h.symm
      simp [hT, hT']

private theorem dartRevM_val (P : DirectedProblem V d) (x : Option V × V) :
    (dartRevM P x).val = ContactAsm.dartRev P x := by
  rcases x with ⟨p, c⟩
  cases p with
  | none => rfl
  | some y =>
    simp only [dartRevM, ContactAsm.dartRev, val_bind, memSM_val, adjGM_val]
    by_cases hy : y ∈ P.S <;> by_cases ha : P.G.Adj c y <;> simp [hy, ha]

private theorem ballStepM_val (P : DirectedProblem V d) (L : List (Option V × V)) :
    (ballStepM P L).val = ContactAsm.ballStep P L := by
  simp only [ballStepM, ContactAsm.ballStep, val_bind, flatMapL_val, KEnum2.dartSuccM_val,
    dartRevM_val, val_pure, mulN_val, addN_val, dedupL_val]
  congr 1; congr 1; funext x
  simp

private theorem ballIterM_val (P : DirectedProblem V d) :
    ∀ (k : ℕ) (L : List (Option V × V)), (ballIterM P k L).val = ContactAsm.ballIter P k L
  | 0, _ => rfl
  | k + 1, L => by
    simp only [ballIterM, ContactAsm.ballIter, val_bind, ballStepM_val]
    exact ballIterM_val P k _

private theorem ballLM_val (P : DirectedProblem V d) (r : ℕ) (p : Option V) (c : V) :
    (ballLM P r p c).val = ContactAsm.ballL P r p c := by
  simp only [ballLM, ContactAsm.ballL, val_bind, memSM_val]
  by_cases hc : c ∈ P.S
  · simp [hc, ballIterM_val]
  · simp [hc]

private theorem ballLawM_val (P : DirectedProblem V d) (r : ℕ)
    (i : Fin (ContactAsm.ballReadQ P r).k) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (T : List V) :
    (ballLawM P r p c T).val = (ContactAsm.ballReadQ P r).law i t p c ℓ T := by
  simp only [ballLawM, ContactAsm.ballReadQ, val_bind, ballLM_val, listEqM_val]
  by_cases h : T = ContactAsm.ballL P r p c
  · simp [h]
  · have h' : ¬ (ContactAsm.ballL P r p c = T) := fun e => h e.symm
    simp [h, h']

private theorem nilLawM_val (T : List V) :
    (nilLawM d T).val = if T = [] then 1 else 0 := by
  simp only [nilLawM, val_bind, listEqM_val]
  by_cases h : T = []
  · simp [h]
  · have h' : ¬ ([] = T) := fun e => h e.symm
    simp [h, h']

private theorem targetM_val (P : DirectedProblem V d) (p : Option V) (c : V) (ℓ : Letter d) :
    (targetM P p c ℓ).val = AH.dummyTarget P p c ℓ := by
  simp only [targetM, AH.dummyTarget, val_bind, slotM_val]
  cases P.slots c p (ℓ.1 ℓ.2) with
  | none => rfl
  | some x =>
    simp only [val_bind, memSM_val]
    by_cases hc : c ∈ P.S <;> by_cases hx : x ∈ P.S <;> simp [hc, hx]

private theorem append_law_eq {𝔗₁ 𝔗₂ : PublicTable V d}
    (i : Fin (𝔗₁.append 𝔗₂).k) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    (𝔗₁.append 𝔗₂).law i t p c ℓ T =
      if h : i.val < 𝔗₁.k then 𝔗₁.law ⟨i.val, h⟩ t p c ℓ T
      else 𝔗₂.law ⟨i.val - 𝔗₁.k,
        by have hlt : i.val < 𝔗₁.k + 𝔗₂.k := i.isLt; omega⟩ t p c ℓ T := by
  by_cases h : i.val < 𝔗₁.k
  · rw [dif_pos h]
    have hi : i = Fin.castAdd 𝔗₂.k ⟨i.val, h⟩ := Fin.ext rfl
    conv_lhs => rw [hi]
    rw [PublicTable.append_law_castAdd]
  · rw [dif_neg h]
    have hlt : i.val - 𝔗₁.k < 𝔗₂.k := by have hlt' : i.val < 𝔗₁.k + 𝔗₂.k := i.isLt; omega
    have hi : i = Fin.natAdd 𝔗₁.k ⟨i.val - 𝔗₁.k, hlt⟩ := by
      ext; simp only [Fin.val_natAdd]; omega
    conv_lhs => rw [hi]
    rw [PublicTable.append_law_natAdd]

private theorem revTableC_k (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) :
    (revTableC P H κ c).k = 1 := rfl

private theorem reqTableC_k (P : DirectedProblem V d) (B Q : ℕ) :
    (reqTableC P B Q).k = 1 := rfl

private theorem baseLawM_val (P : DirectedProblem V d) (H : ℕ) (κ c₀ : ℚ) (B Q r₁ : ℕ)
    (j : Fin (readBaseC P H κ c₀ B Q r₁).k) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (T : List V) :
    (baseLawM P H κ c₀ B Q r₁ j.val p c T).val =
      (readBaseC P H κ c₀ B Q r₁).law j t p c ℓ T := by
  have hj : j.val < 6 := j.isLt
  unfold readBaseC at j ⊢
  simp only [append_law_eq]
  simp only [revTableC_k, reqTableC_k, PublicTable.append_k, baseLawM, val_bind, eqN_val]
  by_cases h0 : j.val = 0
  · simp only [h0, decide_true, ↓reduceIte]
    split_ifs <;> first | omega | exact revLawM_val P H κ c₀ ⟨0, Nat.zero_lt_one⟩ t p c ℓ T
  · by_cases h5 : j.val = 5
    · simp only [h5, show ¬ (5 = 0) by omega, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      split_ifs <;> first | omega | exact ballLawM_val P r₁ ⟨0, Nat.zero_lt_one⟩ t p c ℓ T
    · simp only [h0, h5, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases (show j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 by omega) with h | h | h | h <;>
        simp only [h] <;>
        (split_ifs <;> first | omega | exact reqLawM_val P B Q _ t p c ℓ T)

private theorem readLawM_val (P : DirectedProblem V d) (H : ℕ) (κ c₀ : ℚ) (B Q r₁ : ℕ)
    (j : Fin (readTableC P H κ c₀ B Q r₁).k) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d)
    (T : List V) :
    (readLawM P H κ c₀ B Q r₁ j.val p c ℓ T).val =
      (readTableC P H κ c₀ B Q r₁).law j t p c ℓ T := by
  have hj : j.val < 12 := j.isLt
  unfold readTableC at j ⊢
  rw [append_law_eq]
  have hk : (readBaseC P H κ c₀ B Q r₁).k = 6 := rfl
  simp only [readLawM, val_bind, ltN_val]
  by_cases h : j.val < 6
  · simp only [h, decide_true, ↓reduceIte]
    rw [dif_pos (by omega)]
    exact baseLawM_val P H κ c₀ B Q r₁ ⟨j.val, by omega⟩ t p c ℓ T
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, val_bind, subN_val, targetM_val]
    rw [dif_neg (by omega)]
    simp only [AH.dummyTable]
    cases AH.dummyTarget P p c ℓ with
    | none => exact nilLawM_val T
    | some x =>
      have hlt : j.val - (readBaseC P H κ c₀ B Q r₁).k < (readBaseC P H κ c₀ B Q r₁).k := by omega
      have heq : j.val - 6 = j.val - (readBaseC P H κ c₀ B Q r₁).k := by omega
      rw [heq]
      exact baseLawM_val P H κ c₀ B Q r₁ ⟨j.val - (readBaseC P H κ c₀ B Q r₁).k, hlt⟩
        (t + 1) (some c) x ℓ T

private theorem find?_finRange_div {m n : ℕ} (hn : 0 < n) (s : Fin (m * n)) :
    (List.finRange m).find? (fun x => decide (s.val < n * (x.val + 1))) = some s.divNat := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨?_, s.divNat.val, by rw [List.length_finRange]; exact s.divNat.isLt,
    by rw [List.getElem_finRange]; ext; rfl, ?_⟩
  · apply decide_eq_true
    have hdiv := Nat.div_add_mod s.val n
    have hmod := Nat.mod_lt s.val hn
    have hval : s.divNat.val = s.val / n := rfl
    rw [hval, Nat.mul_add, mul_one]
    omega
  · intro j hj
    simp only [List.getElem_finRange, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    have hj1 : j + 1 ≤ s.val / n := hj
    calc n * (j + 1) ≤ n * (s.val / n) := Nat.mul_le_mul_left n hj1
      _ ≤ s.val := Nat.mul_div_le s.val n

private theorem getD_lettersQ_eq_letterOfC (d : ℕ) (x : Fin (nL d)) (ℓ : Letter d) :
    (KEnum.lettersQ d).getD x.val ℓ = letterOfC d x := by
  have hlt : x.val < (KEnum.lettersQ d).length := by rw [lettersQ_length_nL]; exact x.isLt
  rw [List.getD_eq_getElem _ _ hlt]
  rfl

private theorem uada_law_1 (P : DirectedProblem V d) (𝔄 : PublicTable V d) (h𝔄 : 𝔄.k = 12)
    (R t : ℕ) (i : Fin (uadaTableC P (fun _ => 𝔄) R t).k) (h1 : i.val < 12)
    (p : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    (uadaTableC P (fun _ => 𝔄) R t).law i t p c ℓ T = 𝔄.law ⟨i.val, by omega⟩ t p c ℓ T := by
  unfold uadaTableC at i ⊢
  have hβ : (ContactAsm.ballReadQ P (R + 1)).k = 1 := rfl
  rw [append_law_eq, dif_pos (by simp only [PublicTable.append_k, h𝔄, hβ]; omega),
    append_law_eq, dif_pos (by dsimp only; omega)]

private theorem uada_law_2 (P : DirectedProblem V d) (𝔄 : PublicTable V d) (h𝔄 : 𝔄.k = 12)
    (R t : ℕ) (i : Fin (uadaTableC P (fun _ => 𝔄) R t).k) (h1 : i.val = 12)
    (p : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    (uadaTableC P (fun _ => 𝔄) R t).law i t p c ℓ T =
      (ContactAsm.ballReadQ P (R + 1)).law ⟨0, Nat.zero_lt_one⟩ t p c ℓ T := by
  unfold uadaTableC at i ⊢
  have hβ : (ContactAsm.ballReadQ P (R + 1)).k = 1 := rfl
  rw [append_law_eq, dif_pos (by simp only [PublicTable.append_k, h𝔄, hβ]; omega),
    append_law_eq, dif_neg (by dsimp only; omega)]
  rfl

private theorem uada_law_3 (P : DirectedProblem V d) (𝔄 : PublicTable V d) (h𝔄 : 𝔄.k = 12)
    (R t : ℕ) (i : Fin (uadaTableC P (fun _ => 𝔄) R t).k) (h1 : 13 ≤ i.val) (h2 : i.val < 25)
    (p : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    (uadaTableC P (fun _ => 𝔄) R t).law i t p c ℓ T =
      𝔄.law ⟨i.val - 13, by omega⟩ t p c ℓ T := by
  unfold uadaTableC at i ⊢
  have hβ : (ContactAsm.ballReadQ P (R + 1)).k = 1 := rfl
  have hS : (shiftTableC P 𝔄).k = nL d * 12 := by simp [shiftTableC, h𝔄]
  rw [append_law_eq, dif_neg (by simp only [PublicTable.append_k, h𝔄, hβ]; omega),
    append_law_eq, dif_pos (by simp only [PublicTable.append_k, h𝔄, hβ, hS]; omega),
    append_law_eq, dif_pos (by simp only [PublicTable.append_k, h𝔄, hβ, hS]; omega),
    append_law_eq, dif_pos (by simp only [PublicTable.append_k, h𝔄, hβ]; omega)]
  have heq : (⟨i.val - (𝔄.append (ContactAsm.ballReadQ P (R + 1))).k,
      by simp only [PublicTable.append_k, h𝔄, hβ]; omega⟩ : Fin 𝔄.k) =
      ⟨i.val - 13, by omega⟩ := Fin.ext (by simp only [PublicTable.append_k, h𝔄, hβ])
  rw [heq]

private theorem uada_law_4 (P : DirectedProblem V d) (𝔄 : PublicTable V d) (h𝔄 : 𝔄.k = 12)
    (R t : ℕ) (i : Fin (uadaTableC P (fun _ => 𝔄) R t).k) (h1 : 25 ≤ i.val)
    (h2 : i.val - 25 < 12 * nL d) (p : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    (uadaTableC P (fun _ => 𝔄) R t).law i t p c ℓ T =
      (shiftTableC P 𝔄).law ⟨i.val - 25, by simp only [shiftTableC, h𝔄]; omega⟩ t p c ℓ T := by
  unfold uadaTableC at i ⊢
  have hβ : (ContactAsm.ballReadQ P (R + 1)).k = 1 := rfl
  have hS : (shiftTableC P 𝔄).k = nL d * 12 := by simp [shiftTableC, h𝔄]
  rw [append_law_eq, dif_neg (by simp only [PublicTable.append_k, h𝔄, hβ]; omega),
    append_law_eq, dif_pos (by simp only [PublicTable.append_k, h𝔄, hβ, hS]; omega),
    append_law_eq, dif_pos (by simp only [PublicTable.append_k, h𝔄, hβ, hS]; omega),
    append_law_eq, dif_neg (by simp only [PublicTable.append_k, h𝔄, hβ]; omega)]
  have heq : (⟨i.val - (𝔄.append (ContactAsm.ballReadQ P (R + 1))).k - 𝔄.k,
      by simp only [PublicTable.append_k, h𝔄, hβ, hS]; omega⟩ : Fin (shiftTableC P 𝔄).k) =
      ⟨i.val - 25, by simp only [shiftTableC, h𝔄]; omega⟩ :=
    Fin.ext (by simp only [PublicTable.append_k, h𝔄, hβ]; omega)
  rw [heq]

private theorem uada_law_5 (P : DirectedProblem V d) (𝔄 : PublicTable V d) (h𝔄 : 𝔄.k = 12)
    (R t : ℕ) (i : Fin (uadaTableC P (fun _ => 𝔄) R t).k) (h1 : 25 + 12 * nL d ≤ i.val)
    (p : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    (uadaTableC P (fun _ => 𝔄) R t).law i t p c ℓ T =
      (ContactAsm.ballReadQ P (R + 1)).law ⟨0, Nat.zero_lt_one⟩ t p c ℓ T := by
  unfold uadaTableC at i ⊢
  have hβ : (ContactAsm.ballReadQ P (R + 1)).k = 1 := rfl
  have hS : (shiftTableC P 𝔄).k = nL d * 12 := by simp [shiftTableC, h𝔄]
  rw [append_law_eq, dif_neg (by simp only [PublicTable.append_k, h𝔄, hβ]; omega), append_law_eq]
  by_cases h5 : i.val - (𝔄.append (ContactAsm.ballReadQ P (R + 1))).k <
      ((𝔄.append (shiftTableC P 𝔄)).append (ContactAsm.ballReadQ P (R + 1))).k
  · rw [dif_pos h5, append_law_eq, dif_neg (by simp only [PublicTable.append_k, h𝔄, hβ, hS]; omega)]
    rfl
  · rw [dif_neg h5]
    rfl

end Helpers

section TM

variable {d : ℕ}

/-- **TM-LAW.** `tabLawM` computes the law of `tabQ` at every trial and tuple. -/
theorem tabLawM_val_proof (tp : TabParams) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ) (q : ℚ) (t : ℕ)
    (i : Fin (tabQ tp V P Dp n q t).tab.k) (p : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    (tabLawM tp P n q i.val p c ℓ T).val = (tabQ tp V P Dp n q t).tab.law i t p c ℓ T := by
  dsimp only [tabQ] at i ⊢
  have h𝔄k :
      (readTableC P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁).k = 12 := rfl
  unfold tabLawM
  rw [val_bind, kOfM_val, val_bind, mulN_val, val_bind, mulN_val, val_bind, addN_val,
    val_bind, KEnum.lettersQM_val, val_bind, lengthL_val, lettersQ_length_nL,
    val_bind, mulN_val, val_bind, ltN_val]
  by_cases h1 : i.val < 12
  · rw [if_pos (decide_eq_true h1), uada_law_1 P _ h𝔄k tp.R t i h1]
    exact readLawM_val P _ tp.κ tp.c tp.B _ tp.r₁ ⟨i.val, h1⟩ t p c ℓ T
  · rw [if_neg (by rw [decide_eq_false h1]; decide), val_bind, subN_val, val_bind, eqN_val]
    by_cases h2 : i.val - 12 = 0
    · rw [if_pos (decide_eq_true h2), uada_law_2 P _ h𝔄k tp.R t i (by omega)]
      exact ballLawM_val P (tp.R + 1) ⟨0, Nat.zero_lt_one⟩ t p c ℓ T
    · rw [if_neg (by rw [decide_eq_false h2]; decide), val_bind, subN_val, val_bind, ltN_val]
      by_cases h3 : i.val - 12 - 1 < 12
      · rw [if_pos (decide_eq_true h3), uada_law_3 P _ h𝔄k tp.R t i (by omega) (by omega)]
        have heq : i.val - 12 - 1 = i.val - 13 := by omega
        rw [heq]
        exact readLawM_val P _ tp.κ tp.c tp.B _ tp.r₁ ⟨i.val - 13, by omega⟩ t p c ℓ T
      · rw [if_neg (by rw [decide_eq_false h3]; decide), val_bind, subN_val, val_bind, ltN_val]
        by_cases h4 : i.val - 12 - 1 - 12 < 12 * nL d
        · rw [if_pos (decide_eq_true h4), uada_law_4 P _ h𝔄k tp.R t i (by omega) (by omega)]
          rw [val_bind, targetM_val]
          simp only [shiftTableC]
          have htg : AH.dummyTarget P p c ℓ = P.shiftTarget p c ℓ := rfl
          rw [htg]
          cases P.shiftTarget p c ℓ with
          | none => exact nilLawM_val T
          | some u =>
            rw [val_bind, mapL_val, val_bind, findL_val]
            have hlams : (List.finRange (nL d)).map
                (fun x : Fin (nL d) => (pure x : TimeM (Fin (nL d))).val) =
                List.finRange (nL d) := by simp
            rw [hlams]
            have hpred : (fun x : Fin (nL d) =>
                (addN x.val 1 >>= fun x1 => mulN 12 x1 >>= fun hi =>
                  ltN (i.val - 12 - 1 - 12) hi).val) =
                fun x : Fin (nL d) => decide ((i.val - 25) < 12 * (x.val + 1)) := by
              funext x
              rw [val_bind, addN_val, val_bind, mulN_val, ltN_val]
              have heq : i.val - 12 - 1 - 12 = i.val - 25 := by omega
              rw [heq]
            rw [hpred]
            let s : Fin (nL d * 12) := ⟨i.val - 25, by omega⟩
            rw [find?_finRange_div (m := nL d) (n := 12) (by omega) s]
            rw [val_bind, mulN_val, val_bind, subN_val, val_bind, getL_val,
              getD_lettersQ_eq_letterOfC, finProdFinEquiv_symm_apply]
            have h1' : (⟨i.val - 25, by simp only [h𝔄k]; omega⟩ :
                Fin (nL d * (readTableC P (tp.CH * kOf tp n q) tp.κ tp.c tp.B
                  (tp.CQ * kOf tp n q) tp.r₁).k)).divNat = s.divNat :=
              Fin.ext (by simp only [Fin.divNat, h𝔄k]; rfl)
            have h2' : i.val - 12 - 1 - 12 - 12 * s.divNat.val =
                (⟨i.val - 25, by simp only [h𝔄k]; omega⟩ :
                  Fin (nL d * (readTableC P (tp.CH * kOf tp n q) tp.κ tp.c tp.B
                    (tp.CQ * kOf tp n q) tp.r₁).k)).modNat.val := by
              simp only [Fin.divNat, Fin.modNat, h𝔄k, s]
              have := Nat.div_add_mod (i.val - 25) 12
              omega
            rw [h1', h2']
            exact readLawM_val P _ tp.κ tp.c tp.B _ tp.r₁ _ (t + 1) (some c) u
              (letterOfC d s.divNat) T
        · rw [if_neg (by rw [decide_eq_false h4]; decide), uada_law_5 P _ h𝔄k tp.R t i (by omega)]
          exact ballLawM_val P (tp.R + 1) ⟨0, Nat.zero_lt_one⟩ t p c ℓ T

end TM

end CritFPTAS.MSATab
