import FPTASBoth.HardTabLawBase
import CritFPTAS.MSATabFinal

/-! Finite dispatch for a fixed degree. The extra letter at a shifted
trial comes from finProdFinEquiv in the original public table. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem Letter nL)
open CritFPTAS.MSATab
open CritFPTAS.MSA (TabParams)
namespace FPTASBoth.HardInput.TabLaw
open Problem
open private uada_law_1 uada_law_2
  uada_law_3 uada_law_4 uada_law_5
  readLawM_val ballLawM_val
  from CritFPTAS.MSATabN_tabLawM_val
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048

variable {n d : ℕ}

def block (tp : TabParams) (P : DirectedProblem (Fin n) d) (k j : ℕ)
    (x : Context n) (ℓ : Letter d) (T : List (Fin n)) : ℚ :=
  (readLawM P (tp.CH*k) tp.κ tp.c tp.B (tp.CQ*k) tp.r₁ j x.1 x.2 ℓ T).val

def shifted (tp : TabParams) (P : DirectedProblem (Fin n) d) (k : ℕ)
    (s : Fin (nL d * 12)) (x : Context n) (ℓ : Letter d) (T : List (Fin n)) : ℚ :=
  if (dest P x ℓ).isSome then
    block tp P k (finProdFinEquiv.symm s).2.val (child P x ℓ)
      (letterOfC d (finProdFinEquiv.symm s).1) T
  else if T = [] then 1 else 0

def dispatch (tp : TabParams) (P : DirectedProblem (Fin n) d) (k j : ℕ)
    (x : Context n) (ℓ : Letter d) (T : List (Fin n)) : ℚ :=
  if j < 12 then block tp P k j x ℓ T
  else if j = 12 then (ballLawM P (tp.R+1) x.1 x.2 T).val
  else if j < 25 then block tp P k (j-13) x ℓ T
  else if h : j-25 < 12*nL d then
    shifted tp P k ⟨j-25,by omega⟩ x ℓ T
  else (ballLawM P (tp.R+1) x.1 x.2 T).val

theorem shifted_eq (tp : TabParams) (P : DirectedProblem (Fin n) d) (k t : ℕ)
    (s : Fin (nL d * 12)) (x : Context n) (ℓ : Letter d) (T : List (Fin n)) :
    shifted tp P k s x ℓ T =
      (shiftTableC P (readTableC P (tp.CH*k) tp.κ tp.c tp.B (tp.CQ*k) tp.r₁)).law
        s t x.1 x.2 ℓ T := by
  have he : dest P x ℓ = P.shiftTarget x.1 x.2 ℓ := rfl
  simp only [shifted,child,he,shiftTableC]
  cases P.shiftTarget x.1 x.2 ℓ with
  | none => rfl
  | some v =>
    exact readLawM_val P _ tp.κ tp.c tp.B _ tp.r₁ (finProdFinEquiv.symm s).2
      (t+1) (some x.2) v (letterOfC d (finProdFinEquiv.symm s).1) T

theorem dispatch_eq (tp : TabParams) (P : DirectedProblem (Fin n) d)
    (Dp : Fin n → ℚ) (m : ℕ) (q : ℚ) (t : ℕ) (i : Fin (tabQ tp (Fin n) P Dp m q t).tab.k)
    (x : Context n) (ℓ : Letter d) (T : List (Fin n)) :
    dispatch tp P (kOf tp m q) i.val x ℓ T =
      (tabQ tp (Fin n) P Dp m q t).tab.law i t x.1 x.2 ℓ T := by
  dsimp only [tabQ] at i ⊢
  have ha :
      (readTableC P (tp.CH*kOf tp m q) tp.κ tp.c tp.B (tp.CQ*kOf tp m q) tp.r₁).k = 12 := rfl
  unfold dispatch
  by_cases h1 : i.val < 12
  · rw [if_pos h1,uada_law_1 P _ ha tp.R t i h1]
    exact readLawM_val P _ tp.κ tp.c tp.B _ tp.r₁ ⟨i.val,h1⟩ t x.1 x.2 ℓ T
  rw [if_neg h1]
  by_cases h2 : i.val = 12
  · rw [if_pos h2,uada_law_2 P _ ha tp.R t i h2]
    exact ballLawM_val P (tp.R+1) ⟨0,Nat.zero_lt_one⟩ t x.1 x.2 ℓ T
  rw [if_neg h2]
  by_cases h3 : i.val < 25
  · rw [if_pos h3,uada_law_3 P _ ha tp.R t i (by omega) h3]
    exact readLawM_val P _ tp.κ tp.c tp.B _ tp.r₁ ⟨i.val-13,by omega⟩ t x.1 x.2 ℓ T
  rw [if_neg h3]
  by_cases h4 : i.val-25 < 12*nL d
  · rw [dif_pos h4,uada_law_4 P _ ha tp.R t i (by omega) h4]
    exact shifted_eq tp P _ t _ x ℓ T
  · rw [dif_neg h4,uada_law_5 P _ ha tp.R t i (by omega)]
    exact ballLawM_val P (tp.R+1) ⟨0,Nat.zero_lt_one⟩ t x.1 x.2 ℓ T

section Realizations
variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A} {N k : E → ℕ}
  {P : ∀ a, DirectedProblem (Fin (N a)) d} {x : ∀ a, Context (N a)}
  {ℓ : E → Letter d} {T : ∀ a, List (Fin (N a))}

theorem readShifted (tp : TabParams) (s : Fin (nL d * 12)) (hd : Depths d tp e ρ k)
    (hg : Realize e ρ encRaw (fun a => Problem.pack (P a)))
    (hx : Realize e ρ encDart (fun a => dart (x a)))
    (hℓ : Realize e ρ encUnary (fun a => Keys.packLetter (ℓ a)))
    (ht : Realize e ρ encVertices (fun a => report (T a))) :
    Realize e ρ encRat (fun a => shifted tp (P a) (k a) s (x a) (ℓ a) (T a)) := by
  have hs := readDest (P := P) (x := x) (ℓ := ℓ) hg hx hℓ
  have hc := readChild (P := P) (x := x) (ℓ := ℓ) hx hs
  let l := letterOfC d (finProdFinEquiv.symm s).1
  have h1 := readTwelve (P := P) (x := fun a => child (P a) (x a) (ℓ a))
    (T := T) (ℓ := fun _ => l) tp (finProdFinEquiv.symm s).2.val hd hg hc
    (Realize.const ρ e encUnary (Keys.packLetter l)) ht
  have h0 := pointMass (T := T) (U := fun _ => []) ht (Realize.const ρ e encVertices [])
  exact readBranch (P := P) (x := x) (ℓ := ℓ) hs h1 h0

theorem readDispatch (tp : TabParams) (j : ℕ) (hd : Depths d tp e ρ k)
    (hg : Realize e ρ encRaw (fun a => Problem.pack (P a)))
    (hx : Realize e ρ encDart (fun a => dart (x a)))
    (hℓ : Realize e ρ encUnary (fun a => Keys.packLetter (ℓ a)))
    (ht : Realize e ρ encVertices (fun a => report (T a))) :
    Realize e ρ encRat (fun a => dispatch tp (P a) (k a) j (x a) (ℓ a) (T a)) := by
  have hb := readBallLaw (P := P) (x := x) (T := T) (tp.R+1) ℓ hg hx ht
  have hu := fun r => readTwelve (P := P) (x := x) (ℓ := ℓ) (T := T) tp r hd hg hx hℓ ht
  by_cases h1 : j < 12
  · simp only [dispatch,if_pos h1]
    exact hu j
  by_cases h2 : j = 12
  · simp only [dispatch,if_neg h1,if_pos h2]
    exact hb
  by_cases h3 : j < 25
  · simp only [dispatch,if_neg h1,if_neg h2,if_pos h3]
    exact hu (j-13)
  by_cases h4 : j-25 < 12*nL d
  · simp only [dispatch,if_neg h1,if_neg h2,if_neg h3,dif_pos h4]
    exact readShifted (P := P) (x := x) (ℓ := ℓ) (T := T) tp _ hd hg hx hℓ ht
  · simp only [dispatch,if_neg h1,if_neg h2,if_neg h3,dif_neg h4]
    exact hb

theorem readTableLaw (tp : TabParams) (Dp : ∀ a, Fin (N a) → ℚ)
    (m : E → ℕ) (q : E → ℚ) (t : E → ℕ)
    (i : ∀ a, Fin (tabQ tp (Fin (N a)) (P a) (Dp a) (m a) (q a) (t a)).tab.k)
    (hd : Depths d tp e ρ (fun a => kOf tp (m a) (q a)))
    (hg : Realize e ρ encRaw (fun a => Problem.pack (P a)))
    (hi : Realize e ρ encUnary (fun a => (i a).val))
    (hx : Realize e ρ encDart (fun a => dart (x a)))
    (hℓ : Realize e ρ encUnary (fun a => Keys.packLetter (ℓ a)))
    (ht : Realize e ρ encVertices (fun a => report (T a))) :
    Realize e ρ encRat (fun a =>
      (tabQ tp (Fin (N a)) (P a) (Dp a) (m a) (q a) (t a)).tab.law
        (i a) (t a) (x a).1 (x a).2 (ℓ a) (T a)) := by
  let j : E → Fin (27 + 12*nL d) := fun a =>
    ⟨(i a).val, by
      rw [← tabQ_k_eq tp (Fin (N a)) (P a) (Dp a) (m a) (q a) (t a)]
      exact (i a).isLt⟩
  have h := finiteGet (i := j) (f := fun a u =>
      dispatch tp (P a) (kOf tp (m a) (q a)) u.val (x a) (ℓ a) (T a)) hi
    (fun u => readDispatch (P := P) (x := x) (ℓ := ℓ) (T := T) tp u.val hd hg hx hℓ ht) 0
  exact rewriteOutput h (fun a => dispatch_eq tp (P a) (Dp a) (m a) (q a) (t a)
    (i a) (x a) (ℓ a) (T a))
end Realizations

#print axioms dispatch_eq
#print axioms readTableLaw
end FPTASBoth.HardInput.TabLaw
