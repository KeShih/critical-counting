import CritFPTAS.TMStack
import Mathlib.Tactic.Linarith

/-!
# Binary arithmetic on stacks (Milestone B, layer 2)

`TM2_DESIGN.md` §2. Naturals are stored on a stack as bits, least significant bit on top, using
the symbols `Γ'.bit b` of `Computability.Γ'` (the alphabet of `inputEnc`/`outputEnc`).

All arithmetic routines use the control state `St = Option Γ' × Option Γ' × Bool`: two symbol
registers `R1`, `R2` and a carry flag. Every routine starts and ends in the clean state `st0`, so
routines compose by `SProg.seq`, and the halting convention of `polyTime_of_exec` (start and end
in `v₀ = st0`) is met.

* `addLoop`, `addBits`: schoolbook addition on bit lists; `bval_addBits` shows it computes `+`.
* `addP a b c t`: consumes `a`, `b`, writes the sum on the empty stack `c` (scratch `t`).
  `addP_exec` (proved) gives at most `11 m + 12` steps, where `m` is the longer input length.
-/

namespace CritFPTAS.TM

open Computability

variable {K : Type} [DecidableEq K]

/-- Control state of the arithmetic routines: two symbol registers and a carry flag. -/
abbrev St := Option Γ' × Option Γ' × Bool

/-- The clean state. -/
def st0 : St := (none, none, false)

/-- First symbol register. -/
def R1 : SymReg St Γ' where
  rd v := v.1
  wr v x := (x, v.2)
  rd_wr _ _ := rfl
  wr_wr _ _ _ := rfl

/-- Second symbol register. -/
def R2 : SymReg St Γ' where
  rd v := v.2.1
  wr v x := (v.1, x, v.2.2)
  rd_wr _ _ := rfl
  wr_wr _ _ _ := rfl

/-- The bit held by a register; an empty register or a non-bit symbol reads as `false`. -/
def bv : Option Γ' → Bool
  | some (Γ'.bit b) => b
  | _ => false

@[simp] theorem bv_some_bit (b : Bool) : bv (some (Γ'.bit b)) = b := rfl
@[simp] theorem bv_none : bv none = false := rfl

/-- Bits as stack symbols. -/
def bitsΓ (l : List Bool) : List Γ' := l.map Γ'.bit

/-- Value of a bit list, least significant bit first. -/
def bval : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bval l

theorem bval_head_tail (l : List Bool) : bval l = (l.headD false).toNat + 2 * bval l.tail := by
  cases l <;> simp [bval]

/-- Majority of three bits (the carry). -/
def maj (x y c : Bool) : Bool := (x && y) || (x && c) || (y && c)

theorem add3 (x y c : Bool) :
    (xor (xor x y) c).toNat + 2 * (maj x y c).toNat = x.toNat + y.toNat + c.toNat := by
  cases x <;> cases y <;> cases c <;> rfl

/-- Schoolbook addition, missing bits read as `false`; returns the sum bits (one per position of
the longer input) and the final carry. -/
def addLoop (xs ys : List Bool) (c : Bool) : List Bool × Bool :=
  if xs = [] ∧ ys = [] then ([], c) else
    (xor (xor (xs.headD false) (ys.headD false)) c ::
        (addLoop xs.tail ys.tail (maj (xs.headD false) (ys.headD false) c)).1,
      (addLoop xs.tail ys.tail (maj (xs.headD false) (ys.headD false) c)).2)
termination_by xs.length + ys.length
decreasing_by
  all_goals (rcases xs with _ | ⟨x, xs⟩ <;> rcases ys with _ | ⟨y, ys⟩ <;> simp_all <;> omega)

theorem addLoop_value (xs ys : List Bool) (c : Bool) :
    bval (addLoop xs ys c).1 + 2 ^ (addLoop xs ys c).1.length * (addLoop xs ys c).2.toNat =
      bval xs + bval ys + c.toNat := by
  induction xs, ys, c using addLoop.induct with
  | case1 xs ys c h =>
    obtain ⟨rfl, rfl⟩ := h
    rw [addLoop]; simp [bval]
  | case2 xs ys c h ih =>
    rw [addLoop, if_neg h]
    simp only [bval, List.length_cons, pow_succ]
    rw [bval_head_tail xs, bval_head_tail ys]
    have := add3 (xs.headD false) (ys.headD false) c
    have h2 : ∀ L C : ℕ, 2 ^ L * 2 * C = 2 * (2 ^ L * C) := fun L C => by ring
    rw [h2]
    linarith [ih]

theorem addLoop_length (xs ys : List Bool) (c : Bool) :
    (addLoop xs ys c).1.length = max xs.length ys.length := by
  induction xs, ys, c using addLoop.induct with
  | case1 xs ys c h => obtain ⟨rfl, rfl⟩ := h; rw [addLoop]; simp
  | case2 xs ys c h ih =>
    rw [addLoop, if_neg h, List.length_cons, ih]
    rcases xs with _ | ⟨x, xs⟩ <;> rcases ys with _ | ⟨y, ys⟩ <;> simp_all <;> omega

/-- The sum as a bit list. -/
def addBits (xs ys : List Bool) : List Bool :=
  (addLoop xs ys false).1 ++ (if (addLoop xs ys false).2 then [true] else [])

theorem bval_append_single (l : List Bool) (b : Bool) :
    bval (l ++ [b]) = bval l + 2 ^ l.length * b.toNat := by
  induction l with
  | nil => simp [bval]
  | cons x l ih => simp only [List.cons_append, bval, ih, List.length_cons, pow_succ]; ring

/-- **Correctness of `addBits`.** -/
theorem bval_addBits (xs ys : List Bool) : bval (addBits xs ys) = bval xs + bval ys := by
  have h := addLoop_value xs ys false
  unfold addBits
  cases hc : (addLoop xs ys false).2
  · simp only [hc, Bool.toNat_false, mul_zero, add_zero, Bool.false_eq_true, if_false,
      List.append_nil] at h ⊢
    simpa using h
  · simp only [hc, if_true, bval_append_single, Bool.toNat_true] at h ⊢
    simpa using h

theorem addBits_length_le (xs ys : List Bool) :
    (addBits xs ys).length ≤ max xs.length ys.length + 1 := by
  unfold addBits
  rw [List.length_append, addLoop_length]
  split_ifs <;> simp

/-! ## The machine -/

/-- One addition step: push the sum bit on `t`, update the carry, drop both tops, reload them. -/
def addStep (a b t : K) : SProg K Γ' St :=
  .seq (.push t fun v => Γ'.bit (xor (xor (bv v.1) (bv v.2.1)) v.2.2))
    (.seq (.load fun v => (v.1, v.2.1, maj (bv v.1) (bv v.2.1) v.2.2))
      (.seq (.pop a fun v _ => v) (.seq (.pop b fun v _ => v)
        (.seq (.peek a R1.wr) (.peek b R2.wr)))))

/-- The addition loop. -/
def addLoopP (a b t : K) : SProg K Γ' St :=
  .loop (fun v => v.1.isSome || v.2.1.isSome) (addStep a b t)

theorem addLoopP_exec (a b t : K) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    ∀ (xs ys : List Bool) (c : Bool) (acc : List Γ') (S : Stacks K Γ'),
      S a = bitsΓ xs → S b = bitsΓ ys → S t = acc →
      Exec (addLoopP a b t) (((bitsΓ xs).head?, (bitsΓ ys).head?, c), S)
        ((none, none, (addLoop xs ys c).2),
          Function.update (Function.update (Function.update S a []) b []) t
            ((bitsΓ (addLoop xs ys c).1).reverse ++ acc))
        (7 * max xs.length ys.length + 1) := by
  intro xs ys c
  induction xs, ys, c using addLoop.induct with
  | case1 xs ys c h =>
    obtain ⟨rfl, rfl⟩ := h
    intro acc S ha hb ht
    have hfix : Function.update (Function.update (Function.update S a []) b []) t
        ((bitsΓ (addLoop [] [] c).1).reverse ++ acc) = S := by
      rw [addLoop]; simp only [and_self, if_true, bitsΓ, List.map_nil, List.reverse_nil,
        List.nil_append]
      funext j
      by_cases hj : j = t
      · subst hj; simp [ht]
      · by_cases hjb : j = b
        · subst hjb; simp [Function.update_of_ne hj, hb, bitsΓ]
        · by_cases hja : j = a
          · subst hja; simp [Function.update_of_ne hj, Function.update_of_ne hjb, ha, bitsΓ]
          · simp [Function.update_of_ne hj, Function.update_of_ne hjb, Function.update_of_ne hja]
    rw [hfix]
    have : (addLoop [] [] c).2 = c := by rw [addLoop]; simp
    rw [this]
    exact Exec.cast (Exec.loop_false (by simp [bitsΓ])) rfl (by simp)
  | case2 xs ys c h ih =>
    intro acc S ha hb ht
    set x := xs.headD false
    set y := ys.headD false
    set c' := maj x y c
    set s := xor (xor x y) c
    -- the stacks after one step
    set S₁ : Stacks K Γ' := Function.update (Function.update (Function.update S t (Γ'.bit s :: acc))
      a (bitsΓ xs.tail)) b (bitsΓ ys.tail) with hS₁
    have h₁a : S₁ a = bitsΓ xs.tail := by simp [hS₁, Function.update_of_ne hab]
    have h₁b : S₁ b = bitsΓ ys.tail := by simp [hS₁]
    have h₁t : S₁ t = Γ'.bit s :: acc := by
      simp [hS₁, Function.update_of_ne hbt.symm, Function.update_of_ne hat.symm]
    have hreg : ∀ l : List Bool, bv (bitsΓ l).head? = l.headD false := by
      intro l; cases l <;> simp [bitsΓ]
    have hstep : Exec (addStep a b t) (((bitsΓ xs).head?, (bitsΓ ys).head?, c), S)
        (((bitsΓ xs.tail).head?, (bitsΓ ys.tail).head?, c'), S₁) 6 := by
      have e := Exec.seq (Exec.push t (fun v => Γ'.bit (xor (xor (bv v.1) (bv v.2.1)) v.2.2))
          ((bitsΓ xs).head?, (bitsΓ ys).head?, c) S)
        (Exec.seq (Exec.load (fun v => (v.1, v.2.1, maj (bv v.1) (bv v.2.1) v.2.2)) _ _)
          (Exec.seq (Exec.pop a (fun v _ => v) _ _) (Exec.seq (Exec.pop b (fun v _ => v) _ _)
            (Exec.seq (Exec.peek a R1.wr _ _) (Exec.peek b R2.wr _ _)))))
      refine Exec.cast e ?_ rfl
      simp only [hreg, R1, R2, Prod.mk.injEq]
      have hU1a : ∀ L : List Γ', Function.update S t L a = bitsΓ xs := by
        intro L; rw [Function.update_of_ne hat, ha]
      have hU1b : ∀ L : List Γ', Function.update S t L b = bitsΓ ys := by
        intro L; rw [Function.update_of_ne hbt, hb]
      refine ⟨⟨?_, ?_, rfl⟩, ?_⟩
      · rw [Function.update_of_ne hab, Function.update_self, hU1a]
        simp [bitsΓ, List.map_tail]
      · rw [Function.update_self, Function.update_of_ne hab.symm, hU1b]
        simp [bitsΓ, List.map_tail]
      · funext j
        by_cases hjb : j = b
        · subst hjb
          rw [Function.update_self, Function.update_of_ne hab.symm, hU1b]
          simp [hS₁, bitsΓ, List.map_tail]
        · by_cases hja : j = a
          · subst hja
            rw [Function.update_of_ne hjb, Function.update_self, hU1a]
            simp [hS₁, Function.update_of_ne hjb, bitsΓ, List.map_tail]
          · rw [Function.update_of_ne hjb, Function.update_of_ne hja]
            by_cases hjt : j = t
            · subst hjt; simp [hS₁, Function.update_of_ne hjb, Function.update_of_ne hja, ht, s, x, y]
            · simp [hS₁, Function.update_of_ne hjb, Function.update_of_ne hja, Function.update_of_ne hjt]
    have hrest := ih (Γ'.bit s :: acc) S₁ h₁a h₁b h₁t
    have hval : addLoop xs ys c = (s :: (addLoop xs.tail ys.tail c').1, (addLoop xs.tail ys.tail c').2) := by
      rw [addLoop, if_neg h]
    have hlen : max xs.length ys.length = max xs.tail.length ys.tail.length + 1 := by
      rcases xs with _ | ⟨x, xs⟩ <;> rcases ys with _ | ⟨y, ys⟩ <;> simp_all <;> omega
    rw [hval]
    refine Exec.cast (Exec.loop_true ?_ hstep hrest) ?_ (by rw [hlen]; ring)
    · rcases xs with _ | ⟨x, xs⟩ <;> rcases ys with _ | ⟨y, ys⟩ <;> simp_all [bitsΓ]
    · congr 1
      funext j
      by_cases hj : j = t
      · subst hj; simp [h₁t, bitsΓ, List.reverse_cons]
      · by_cases hjb : j = b
        · subst hjb; simp [Function.update_of_ne hj]
        · by_cases hja : j = a
          · subst hja; simp [Function.update_of_ne hj, Function.update_of_ne hjb]
          · simp [hS₁, Function.update_of_ne hj, Function.update_of_ne hjb, Function.update_of_ne hja]

/-- Push a final `1` if the carry is set, and clear the carry. -/
def carryOut (t : K) : SProg K Γ' St :=
  .ite (fun v => v.2.2) (.seq (.push t fun _ => Γ'.bit true) (.load fun v => (v.1, v.2.1, false)))
    (.load id)

/-- **Addition**: consume `a` and `b`, write `a + b` on `c`, using the scratch stack `t`. -/
def addP (a b c t : K) : SProg K Γ' St :=
  .seq (.peek a R1.wr) (.seq (.peek b R2.wr)
    (.seq (addLoopP a b t) (.seq (carryOut t) (moveAll t c R1))))

/-- **Specification of `addP`.** From the clean state, with `a`, `b` holding the bit lists `xs`,
`ys` and `c`, `t` empty, the routine ends in the clean state. Stacks `a` and `b` are emptied,
`c` holds `addBits xs ys` (value `bval xs + bval ys` by `bval_addBits`), and every other stack is
unchanged. It takes at most `11 max(|xs|,|ys|) + 12` steps. -/
theorem addP_exec (a b c t : K) (hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t) (hbc : b ≠ c)
    (hbt : b ≠ t) (hct : c ≠ t) (xs ys : List Bool) (S : Stacks K Γ')
    (ha : S a = bitsΓ xs) (hb : S b = bitsΓ ys) (hc : S c = []) (ht : S t = []) :
    ∃ T ≤ 11 * max xs.length ys.length + 12,
      Exec (addP a b c t) (st0, S)
        (st0, Function.update (Function.update (Function.update S a []) b []) c
          (bitsΓ (addBits xs ys))) T := by
  have e1 := Exec.peek a R1.wr st0 S
  have e2 := Exec.peek b R2.wr (R1.wr st0 (S a).head?) S
  have e3 := addLoopP_exec a b t hab hat hbt xs ys false [] S ha hb ht
  rw [ha] at e1 e2
  rw [hb] at e2
  set r := addLoop xs ys false with hr
  set S₂ := Function.update (Function.update (Function.update S a []) b []) t
    ((bitsΓ r.1).reverse ++ []) with hS₂
  have hS₂c : S₂ c = [] := by
    simp [hS₂, Function.update_of_ne hct, Function.update_of_ne hbc.symm, Function.update_of_ne hac.symm, hc]
  have hlen := addBits_length_le xs ys
  -- the final reversal, in both carry cases
  have hfinal : ∀ (L : List Bool) (S₃ : Stacks K Γ'), S₃ = Function.update S₂ t (bitsΓ L).reverse →
      L = addBits xs ys →
      Exec (moveAll t c R1) (st0, S₃)
        (st0, Function.update (Function.update (Function.update S a []) b []) c
          (bitsΓ (addBits xs ys))) (4 * L.length + 2) := by
    intro L S₃ hS₃ hL
    have e := moveAll_exec t c hct.symm R1 st0 S₃
    have hS₃t : S₃ t = (bitsΓ L).reverse := by simp [hS₃]
    have hS₃c : S₃ c = [] := by simp [hS₃, Function.update_of_ne hct, hS₂c]
    rw [hS₃t, hS₃c] at e
    refine Exec.cast e ?_ (by simp [bitsΓ])
    refine Prod.ext rfl ?_
    funext j
    by_cases hjc : j = c
    · subst hjc; simp [List.reverseAux_eq, hL]
    · simp only [Function.update_of_ne hjc]
      by_cases hjt : j = t
      · subst hjt
        simp [Function.update_of_ne hbt.symm, Function.update_of_ne hat.symm, ht]
      · simp only [Function.update_of_ne hjt, hS₃, hS₂]
  cases hcar : r.2
  · -- no final carry
    have e4 : Exec (carryOut t) ((none, none, r.2), S₂) ((none, none, false), S₂) 2 := by
      rw [hcar]; exact Exec.ite_false rfl (Exec.load id _ _)
    have hL : r.1 = addBits xs ys := by simp [addBits, ← hr, hcar]
    have e5 := hfinal r.1 (Function.update S₂ t (bitsΓ r.1).reverse) rfl hL
    have hS₂eq : Function.update S₂ t (bitsΓ r.1).reverse = S₂ := by
      funext j; by_cases hjt : j = t
      · subst hjt; simp [hS₂]
      · simp [Function.update_of_ne hjt]
    rw [hS₂eq] at e5
    refine ⟨_, ?_, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 e5)))⟩
    have : r.1.length ≤ max xs.length ys.length := by rw [hr, addLoop_length]
    omega
  · -- final carry
    have e4 : Exec (carryOut t) ((none, none, r.2), S₂)
        ((none, none, false), Function.update S₂ t (Γ'.bit true :: S₂ t)) 3 := by
      rw [hcar]
      exact Exec.ite_true rfl (Exec.seq (Exec.push t _ _ _) (Exec.load _ _ _))
    have hL : r.1 ++ [true] = addBits xs ys := by simp [addBits, ← hr, hcar]
    have hS₃ : Function.update S₂ t (Γ'.bit true :: S₂ t) =
        Function.update S₂ t (bitsΓ (r.1 ++ [true])).reverse := by
      congr 1; simp [hS₂, bitsΓ]
    have e5 := hfinal (r.1 ++ [true]) _ hS₃ hL
    refine ⟨_, ?_, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 e5)))⟩
    have : r.1.length ≤ max xs.length ys.length := by rw [hr, addLoop_length]
    simp only [List.length_append, List.length_singleton]
    omega

/-! ## Agreement with Mathlib's binary encoding (used by `inputEnc`) -/

theorem bval_encodePosNum (p : PosNum) : bval (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit1 p ih => simp [encodePosNum, bval, ih, PosNum.cast_bit1]; ring
  | bit0 p ih => simp [encodePosNum, bval, ih, PosNum.cast_bit0]; ring

/-- Mathlib's `encodeNat` is least-significant-bit first with value `n`; on stacks,
`encodingNatΓ'.encode n = bitsΓ (encodeNat n)`. -/
theorem bval_encodeNat (n : ℕ) : bval (encodeNat n) = n := by
  unfold encodeNat
  rcases h : (n : Num) with _ | p
  · have : n = 0 := by simpa using congrArg (fun x : Num => (x : ℕ)) h
    simp [encodeNum, bval, this]
  · have : (p : ℕ) = n := by simpa using (congrArg (fun x : Num => (x : ℕ)) h).symm
    simp [encodeNum, bval_encodePosNum, this]

theorem encodingNatΓ'_eq (n : ℕ) : encodingNatΓ'.encode n = bitsΓ (encodeNat n) := rfl

end CritFPTAS.TM
