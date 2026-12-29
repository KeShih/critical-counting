import FPTASBoth.Machine

/-! Costs of the four conversion phases, including the tests for an empty stack. -/
open Computability Turing Function
namespace FPTASBoth.Wire

variable (T : FinTM2)
abbrev Work := (i : T.K) → List (T.Γ i)
def blank : Work T := fun _ => []
def onlyAt (i : T.K) (l : List (T.Γ i)) : Work T := update (blank T) i l

@[simp] theorem cells_ext (x y : List Γ') (u : Work T) :
    cells T x y u (extPort T) = x := rfl
@[simp] theorem cells_tmp (x y : List Γ') (u : Work T) :
    cells T x y u (tmpPort T) = y := rfl
@[simp] theorem cells_raw (x y : List Γ') (u : Work T) (i : T.K) :
    cells T x y u (.inr i) = u i := rfl

@[simp] theorem update_ext (x y z : List Γ') (u : Work T) :
    update (cells T x y u) (extPort T) z = cells T z y u := by
  funext i
  rcases i with (b|i)
  · cases b
    · rw [show (Sum.inl false : K T) = extPort T from rfl, update_self]; rfl
    · rw [update_of_ne (by simp [extPort])]; rfl
  · rw [update_of_ne (by simp [extPort])]; rfl

@[simp] theorem update_tmp (x y z : List Γ') (u : Work T) :
    update (cells T x y u) (tmpPort T) z = cells T x z u := by
  funext i
  rcases i with (b|i)
  · cases b
    · rw [update_of_ne (by simp [tmpPort])]; rfl
    · rw [show (Sum.inl true : K T) = tmpPort T from rfl, update_self]; rfl
  · rw [update_of_ne (by simp [tmpPort])]; rfl

@[simp] theorem only_self (i : T.K) (x : List (T.Γ i)) : onlyAt T i x i = x :=
  update_self _ _ _
@[simp] theorem only_nil (i : T.K) : onlyAt T i [] = blank T :=
  update_eq_self i (blank T)
@[simp] theorem update_only (i : T.K) (x y : List (T.Γ i)) :
    update (onlyAt T i x) i y = onlyAt T i y := by
  funext j
  by_cases h : j = i
  · subst j; rw [update_self, only_self]
  · simp only [onlyAt, update_of_ne h]

def atPhase (p : Option (L T)) (x y : List Γ') (u : Work T) : Conf T :=
  ⟨p, reset T T.initialState, cells T x y u⟩

variable (b : B)
def rCfg (x : List Γ') (y : List Bool) :=
  atPhase b.tm (some (reading b.tm)) x (y.map Γ'.bit) (blank b.tm)
def sCfg (x y : List Bool) :=
  atPhase b.tm (some (sending b.tm)) [] (x.map Γ'.bit)
    (onlyAt b.tm b.tm.k₀ (y.map b.inputAlphabet.symm))
def dCfg (x y : List Γ') :=
  atPhase b.tm (some (decoding b.tm)) [] y
    (onlyAt b.tm b.tm.k₁ ((pack x).map b.outputAlphabet.symm))
def wCfg (x y : List Γ') :=
  atPhase b.tm (some (writing b.tm)) y x (blank b.tm)
def startRaw (y : List Bool) :=
  atPhase b.tm (some (.inr b.tm.main)) [] []
    (onlyAt b.tm b.tm.k₀ (y.map b.inputAlphabet.symm))
def stopAll (y : List Γ') := atPhase b.tm none y [] (blank b.tm)

theorem read_next (a : Γ') (x : List Γ') (y : List Bool) :
    TM2.step (code b) (rCfg b (a::x) y) =
      some (rCfg b x ((bits a).2.2 :: (bits a).2.1 :: (bits a).1 :: y)) := by
  simp only [rCfg, atPhase, TM2.step, reading, code, readInput, TM2.stepAux, cells_ext,
    cells_tmp, update_ext, update_tmp, List.head?_cons, List.tail_cons, readSym, hasSym,
    Option.isSome_some, Bool.cond_true, first, second, third, Option.getD_some, back, List.map_cons]
  rfl

theorem read_all (x : List Γ') (y : List Bool) :
    go b (x.length+1) (rCfg b x y) = some (sCfg b ((pack x).reverse ++ y) []) := by
  induction x generalizing y with
  | nil =>
    change TM2.step (code b) (rCfg b [] y) = _
    simp only [rCfg, sCfg, atPhase, TM2.step, reading, code, readInput, TM2.stepAux,
      cells_ext, update_ext, List.head?_nil, List.tail_nil, readSym, hasSym,
      Option.isSome_none, Bool.cond_false, back, pack_nil, List.reverse_nil, List.nil_append,
      List.map_nil, only_nil]
    rfl
  | cons a l ih =>
    rw [List.length_cons]
    refine tick b (read_next b a l y) ?_
    simpa only [pack_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] using ih ((bits a).2.2 :: (bits a).2.1 :: (bits a).1 :: y)

theorem send_next (a : Bool) (x y : List Bool) :
    TM2.step (code b) (sCfg b (a::x) y) = some (sCfg b x (a::y)) := by
  simp only [sCfg, atPhase, TM2.step, sending, code, sendInput, TM2.stepAux, cells_tmp,
    cells_raw, update_tmp, update_work, only_self, update_only, List.head?_cons, List.tail_cons,
    readSym, hasSym, Option.isSome_some, Bool.cond_true, Option.getD_some, back, List.map_cons]
  rfl

theorem send_all (x y : List Bool) :
    go b (x.length+1) (sCfg b x y) = some (startRaw b (x.reverse ++ y)) := by
  induction x generalizing y with
  | nil =>
    change TM2.step (code b) (sCfg b [] y) = _
    simp only [sCfg, startRaw, atPhase, TM2.step, sending, code, sendInput, TM2.stepAux,
      cells_tmp, update_tmp, List.head?_nil, List.tail_nil, readSym, hasSym,
      Option.isSome_none, Bool.cond_false, back, List.reverse_nil, List.nil_append, List.map_nil]
    rfl
  | cons a l ih =>
    rw [List.length_cons]
    refine tick b (send_next b a l y) ?_
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] using ih (a::y)

theorem decode_next (a : Γ') (x y : List Γ') :
    TM2.step (code b) (dCfg b (a::x) y) = some (dCfg b x (a::y)) := by
  simp only [dCfg, atPhase, TM2.step, decoding, code, decodeOutput, TM2.stepAux, cells_tmp,
    cells_raw, update_tmp, update_work, only_self, update_only, List.head?_cons, List.tail_cons,
    readBit, nextBit, hasSym, Option.map_some, Option.isSome_some, Bool.cond_true,
    Option.getD_some, back, List.map_cons, pack_cons, Equiv.apply_symm_apply]
  change some (atPhase b.tm (some (decoding b.tm)) []
    (symbol (bits a).1 (bits a).2.1 (bits a).2.2 :: y) _) = _
  rw [symbol_bits]
  rfl

theorem decode_all (x y : List Γ') :
    go b (x.length+1) (dCfg b x y) = some (wCfg b (x.reverse ++ y) []) := by
  induction x generalizing y with
  | nil =>
    change TM2.step (code b) (dCfg b [] y) = _
    simp only [dCfg, wCfg, atPhase, TM2.step, decoding, code, decodeOutput, TM2.stepAux,
      cells_raw, update_work, only_self, update_only, List.head?_nil, List.tail_nil,
      readBit, Option.map_none, hasSym, Option.isSome_none, Bool.cond_false, back,
      pack_nil, List.reverse_nil, List.nil_append, List.map_nil]
    rw [only_nil]
    rfl
  | cons a l ih =>
    rw [List.length_cons]
    refine tick b (decode_next b a l y) ?_
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] using ih (a::y)

theorem write_next (a : Γ') (x y : List Γ') :
    TM2.step (code b) (wCfg b (a::x) y) = some (wCfg b x (a::y)) := by
  simp only [wCfg, atPhase, TM2.step, writing, code, writeOutput, TM2.stepAux, cells_tmp,
    cells_ext, update_tmp, update_ext, List.head?_cons, List.tail_cons, readSym, hasSym,
    Option.isSome_some, Bool.cond_true, Option.getD_some, back]
  rfl

theorem write_all (x y : List Γ') :
    go b (x.length+1) (wCfg b x y) = some (stopAll b (x.reverse ++ y)) := by
  induction x generalizing y with
  | nil =>
    change TM2.step (code b) (wCfg b [] y) = _
    simp only [wCfg, stopAll, atPhase, TM2.step, writing, code, writeOutput, TM2.stepAux,
      cells_tmp, update_tmp, List.head?_nil, List.tail_nil, readSym, hasSym,
      Option.isSome_none, Bool.cond_false, List.reverse_nil, List.nil_append]
    rfl
  | cons a l ih =>
    rw [List.length_cons]
    refine tick b (write_next b a l y) ?_
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] using ih (a::y)

end FPTASBoth.Wire

