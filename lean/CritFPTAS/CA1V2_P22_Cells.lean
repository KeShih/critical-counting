import CritFPTAS.CA1V2_P22_Run

/-!
# CA-1 v2, P22. Decomposition into individual descriptor registers

Compute each matrix unit at a single coordinate. An invalid source
state makes that coordinate zero. The global length test and repeated
writes within a trial are checked separately.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi Trace D11
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

section Cells
variable {A : Type} [DecidableEq A]

def change (j : A) (c : Cell) : Write A → Option Cell
  | .early a e f => if j = a then (if c.1 = e then some (f,c.2) else none) else some c
  | .late a e f => if j = a then (if c.2 = e then some (c.1,f) else none) else some c

theorem write_some (B C : A → Cell) (a : Write A) (h : a.apply B = some C) (j : A) :
    change j (B j) a = some (C j) := by
  cases a with
  | early i e f =>
    simp only [Write.apply,Option.ite_none_right_eq_some,Option.some.injEq] at h
    obtain ⟨hh,rfl⟩ := h
    by_cases hi : j = i <;> simp [change,hi,hh]
  | late i e f =>
    simp only [Write.apply,Option.ite_none_right_eq_some,Option.some.injEq] at h
    obtain ⟨hh,rfl⟩ := h
    by_cases hi : j = i <;> simp [change,hi,hh]

theorem write_none (B : A → Cell) (a : Write A) (h : a.apply B = none) :
    change a.addr (B a.addr) a = none := by
  cases a <;> simp [Write.apply,change,Write.addr] at h ⊢ <;> exact if_neg h

theorem writes_some (B C : A → Cell) (ws : List (Write A))
    (h : ws.foldlM Write.apply B = some C) (j : A) :
    ws.foldlM (change j) (B j) = some (C j) := by
  induction ws generalizing B with
  | nil => cases h; rfl
  | cons a ws ih =>
    rw [List.foldlM_cons] at h ⊢
    obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
    rw [write_some B D a hD j]
    exact ih D h

theorem writes_none (B : A → Cell) (ws : List (Write A))
    (h : ws.foldlM Write.apply B = none) :
    ∃ j, ws.foldlM (change j) (B j) = none := by
  induction ws generalizing B with
  | nil => contradiction
  | cons a ws ih =>
    rw [List.foldlM_cons] at h
    cases he : a.apply B with
    | none =>
      refine ⟨a.addr,?_⟩
      rw [List.foldlM_cons, write_none B a he]
      rfl
    | some D =>
      rw [he] at h
      obtain ⟨j,hj⟩ := ih D h
      refine ⟨j,?_⟩
      rw [List.foldlM_cons,write_some B D a he j]
      exact hj

end Cells

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}

/-- The unconditional change just before a write, including the
permutation even when the flag writes are selected. -/
def Event.before (a : Event L p x) (j : Des L p x) (c : Cell) : Cell :=
  if trialKind a.trial = .f13 ∧ j.1 = a.site then (freeze c.1,c.2) else c

def Event.factor (a : Event L p x) (j : Des L p x) (c : Cell) : ℂ :=
  match trialKind a.trial with
  | .f13 => if j.1 ≠ a.site ∧ c.1 = .opened then D11.factor L p x j a.site else 1
  | .r14 => if j ∉ a.writes.map Write.addr ∧ c.2 then D11.factor L p x j a.site else 1
  | _ => 1

def Event.effect (a : Event L p x) (j : Des L p x) (c : Cell) :=
  a.writes.foldlM (change j) (a.before j c)

def Event.action (a : Event L p x) (B : Bank L p x) :=
  a.writes.foldlM Write.apply (fun j => a.before j (B j))

def Event.Valid (a : Event L p x) := (a.writes.map Write.addr).Nodup

def Event.scalar (a : Event L p x) (B : Bank L p x) :=
  ∏ j, a.factor j (B j)

open Classical in
theorem action_eq (a : Event L p x) (B : Bank L p x) :
    applyAction L p x (trialKind a.trial) a.site ⟨a.writes,1⟩ B =
      if a.Valid then (a.action B).map fun C => (C,MvPolynomial.C (a.scalar B)) else none := by
  classical
  have bind_map {α β : Type} (o : Option α) (f : α → β) :
      (o.bind fun s => some (f s)) = o.map f := by cases o <;> rfl
  cases ht : trialKind a.trial <;>
    simp only [applyAction, Event.Valid,Event.action,Event.before,Event.scalar,Event.factor,
      ht,default13,default14,guard,reduceCtorEq,false_and,true_and,if_false,prod_const_one,
      map_one,mul_one] <;> split <;> simp [bind_map]

/-- Complete contraction at one descriptor, for a given starting cell. -/
def contract (j : Des L p x) : List (Event L p x) → Cell → ℂ
  | [], c => if c = (.empty,false) then 1 else 0
  | a::es, c =>
    match a.effect j c with
    | none => 0
    | some c' => a.factor j c * contract j es c'

def cells (es : List (Event L p x)) (B : Bank L p x) :=
  ∏ j, contract j es (B j)

open Classical in
theorem cells_nil (B : Bank L p x) :
    cells [] B = if B = blank L p x then 1 else 0 := by
  unfold cells
  split
  · rename_i hb
    simp [contract,hb,blank]
  · rename_i hb
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
    apply Finset.prod_eq_zero (mem_univ j)
    change B j ≠ (.empty,false) at hj
    rw [contract,if_neg hj]

theorem cells_some (a : Event L p x) (es : List (Event L p x)) (B C : Bank L p x)
    (h : a.action B = some C) :
    cells (a::es) B = a.scalar B * cells es C := by
  unfold cells Event.scalar
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have he : a.effect j (B j) = some (C j) := writes_some _ _ _ h j
  rw [contract,he]

theorem cells_none (a : Event L p x) (es : List (Event L p x)) (B : Bank L p x)
    (h : a.action B = none) :
    cells (a::es) B = 0 := by
  obtain ⟨j,hj⟩ := writes_none _ _ h
  unfold cells
  apply Finset.prod_eq_zero (mem_univ j)
  change a.effect j (B j) = none at hj
  rw [contract,hj]

def Event.gain (a : Event L p x) := ((p.B : ℂ) * a.rate) ^ a.length

def permitted (es : List (Event L p x)) (q : ℕ) :=
  q + (es.map Event.length).sum ≤ depth L p x ∧ ∀ a ∈ es, a.Valid

open Classical in
def weight (es : List (Event L p x)) (z : State L p x) : RPol :=
  if permitted es z.1.val then
    MvPolynomial.C (cells es z.2) *
      (es.map fun a => MvPolynomial.C a.gain * AH.setE1 a.term.pol).prod
  else 0

theorem run_cons (a : Event L p x) (es : List (Event L p x)) (z : State L p x) :
    run (a::es) z =
      match a.move z with
      | none => []
      | some (z',r) => (run es z').map (a.prepend r) := rfl

theorem weight_cons (a : Event L p x) (es : List (Event L p x)) (z : State L p x) :
    weight (a::es) z =
      match a.move z with
      | none => 0
      | some (z',r) => AH.setE1 r * (AH.setE1 a.term.pol * weight es z') := by
  classical
  have hp : permitted (a :: es) z.1.val ↔
      z.1.val + a.length ≤ depth L p x ∧ a.Valid ∧ permitted es (z.1.val + a.length) := by
    simp only [permitted,List.map_cons,List.sum_cons,List.forall_mem_cons,← Nat.add_assoc]
    constructor
    · rintro ⟨h,hv,hh⟩
      exact ⟨(Nat.le_add_right _ _).trans h,hv,h,hh⟩
    · exact fun ⟨_,hv,h,hh⟩ => ⟨h,hv,hh⟩
  unfold weight Event.move shift
  by_cases hc : z.1.val + a.length ≤ depth L p x
  · rw [dif_pos hc,action_eq]
    by_cases hv : a.Valid
    · rw [if_pos hv]
      cases he : a.action z.2 with
      | none =>
        simp [cells_none a es _ he]
      | some B =>
        simp only [hp,hc,hv,true_and,Option.map_some,Option.bind_eq_bind,Option.bind_some,
          Option.pure_def,cells_some a es _ B he,map_mul,rd5i_setE1_C,Event.gain,
          List.map_cons,List.prod_cons]
        split <;> ring
    · simp [hp,hv]
  · simp [hp,hc]

theorem weight_nil (z : State L p x) :
    ((run [] z).map Term.pol).sum = weight [] z := by
  classical
  have h : permitted [] z.1.val := ⟨by simpa using Nat.le_of_lt_succ z.1.isLt,by simp⟩
  simp only [run,List.foldr_nil,finish,pureTerm,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,weight,if_pos h,cells_nil,List.prod_nil,mul_one]
  split <;> simp

theorem run_weight (es : List (Event L p x)) (z : State L p x) :
    ((run es z).map Term.pol).sum = weight es z := by
  induction es generalizing z with
  | nil => exact weight_nil z
  | cons a es ih =>
    rw [run_cons,weight_cons]
    cases a.move z with
    | none => rfl
    | some y =>
      obtain ⟨z',r⟩ := y
      simp only [List.map_map,Function.comp_def,Event.prepend,List.sum_map_mul_left,ih]

end CritFPTAS.CA1V2J.P22.Run
end
