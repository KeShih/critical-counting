import FPTASBoth.CIT.Data

/-! A uniform bound for the sparse avoidance law at every intermediate
horizon. The model stores its own dimensions in unary. No table depending
on the input graph needs to be fixed in advance. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN
open CriticalCounting.Ising.Cost CriticalCounting.Walks.Cost

namespace FPTASBoth.HardInput.CIT.Avoid

abbrev Entry := State × ℚ
abbrev Row := List Entry
abbrev encEntry := encProd encState encRat
abbrev encRow := encList encEntry

section Size

variable {n J K : ℕ}

def pack (p : CSt (Fin n) J K × ℚ) : Entry := (state p.1,p.2)

/-- Charge the dead state and both possibilities for the predecessor. -/
def count (n J K : ℕ) := ((n+1)*n+1) * ((J+2)*((J+2)*(K+2)))
def stateCap (n J K : ℕ) := 6*n + 4*J + K + 16
def massCap (L r : ℕ) := 2 * (r * Nat.size L + 1)
def bound (n J K L r : ℕ) :=
  count n J K * (2 * (2 * stateCap n J K + 1 + (2 * massCap L r + 2)) + 1)

theorem count_eq (n J K : ℕ) :
    Fintype.card (CSt (Fin n) J K) = count n J K := by
  have hd := Fintype.card_congr (WSt.equivOpt (Fin n))
  simp only [CSt,Fintype.card_prod,hd,Fintype.card_option,Fintype.card_fin,count]

theorem dart_length (a : WSt (Fin n)) :
    (encDart (dart a)).length ≤ 3*n+4 := by
  cases a with
  | dead => exact Nat.zero_le _
  | dart p v =>
    have hv := v.isLt
    have hp : (encOpt (p.map Fin.val)).length ≤ n + 1 := by
      cases p with
      | none => exact Nat.zero_le _
      | some u =>
        simp only [encOpt,Option.map_some,encSilentOption_some,List.length_cons,
          encUnary_apply,List.length_replicate]
        exact Nat.add_le_add_right u.isLt.le _
    simp only [dart,WSt.toDart,Option.map_some,encDart,encSilentOption_some,List.length_cons,
      length_encProd,encUnary_apply,List.length_replicate]
    omega

theorem state_length (a : CSt (Fin n) J K) :
    (encState (state a)).length ≤ stateCap n J K := by
  obtain ⟨u,v,w,t⟩ := a
  have hu := dart_length u
  have hv := v.isLt
  have hw := w.isLt
  have ht := t.isLt
  simp only [encState,state,length_encProd,encUnary_apply,List.length_replicate,stateCap]
  omega

/-- Even in the degenerate case of no letters, every entry that actually
occurs has a positive grid denominator. -/
theorem grid_pos {U V : Type} [DecidableEq U] [DecidableEq V]
    (I : EngA.Inst U V) (F : List V) (u : U) (i : ℕ) (p : U × ℚ)
    (hp : p ∈ EngA.avoidRow I F u i) : 0 < I.L ^ i := by
  cases i with
  | zero => simp
  | succ i =>
    by_cases h : I.L = 0
    · have hm : ∀ x : U × ℚ, EngA.avoidMove I F x = [] := by
        intro x
        unfold EngA.avoidMove
        apply List.flatMap_eq_nil_iff.mpr
        intro a _
        have ha := a.isLt
        omega
      have ht : (EngA.avoidRow I F u i).flatMap (EngA.avoidMove I F) = [] :=
        List.flatMap_eq_nil_iff.mpr (fun x _ => hm x)
      rw [EngA.avoidRow,EngA.avoidStep,ht] at hp
      change p ∈ ([] : List (U × ℚ)) at hp
      exact (List.not_mem_nil hp).elim
    · exact pow_pos (Nat.pos_of_ne_zero h) _

theorem mass_length {U V : Type} [DecidableEq U] [Fintype U] [DecidableEq V]
    (I : EngA.Inst U V) (F : List V) (u : U) {i r : ℕ} (hi : i ≤ r)
    (p : U × ℚ) (hp : p ∈ EngA.avoidRow I F u i) :
    (encRat p.2).length ≤ 2 * massCap I.L r + 2 := by
  have hg := ((EngA.avoidRow_inv I F u i).1 p hp).1
  have hs := OnGrid.sizeQ_le (grid_pos I F u i p hp) hg
  have hd := (size_pow_le I.L i).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) 1)
  simp only [gsz,one_mul] at hs
  apply BitLength.of_size
  unfold massCap
  omega

theorem row_length (I : EngA.Inst (CSt (Fin n) J K) (Fin n))
    (F : List (Fin n)) (u : CSt (Fin n) J K) {i r : ℕ} (hi : i ≤ r) :
    (encRow ((EngA.avoidRow I F u i).map pack)).length ≤ bound n J K I.L r := by
  have hl := (EngA.avoidRow_inv I F u i).2.2
  rw [count_eq] at hl
  unfold bound
  refine BitLength.framed encEntry (by simpa only [List.length_map] using hl) ?_
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  rw [encEntry,pack,length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (state_length p.1)) 1)
    (mass_length I F u hi p hp)

end Size

section Cost

variable {X : Type} {e : X ↪ List Bool} {n J K r : X → ℕ}

theorem count_poly (hn : ComputableInPolyTime n e encUnary)
    (hj : ComputableInPolyTime J e encUnary) (hk : ComputableInPolyTime K e encUnary) :
    ComputableInPolyTime (fun x => count (n x) (J x) (K x)) e encUnary :=
  unary_mul' (unary_add' (unary_mul' (unary_add' hn (const 1)) hn) (const 1))
    (unary_mul' (unary_add' hj (const 2))
      (unary_mul' (unary_add' hj (const 2)) (unary_add' hk (const 2))))

theorem stateCap_poly (hn : ComputableInPolyTime n e encUnary)
    (hj : ComputableInPolyTime J e encUnary) (hk : ComputableInPolyTime K e encUnary) :
    ComputableInPolyTime (fun x => stateCap (n x) (J x) (K x)) e encUnary :=
  unary_add' (unary_add' (unary_add' (unary_mul' (const 6) hn)
    (unary_mul' (const 4) hj)) hk) (const 16)

theorem bound_poly (L : ℕ) (hn : ComputableInPolyTime n e encUnary)
    (hj : ComputableInPolyTime J e encUnary) (hk : ComputableInPolyTime K e encUnary)
    (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun x => bound (n x) (J x) (K x) L (r x)) e encUnary := by
  have hm := unary_mul' (const 2)
    (unary_add' (unary_mul' hr (const (Nat.size L))) (const 1))
  have hs := stateCap_poly hn hj hk
  have ha := unary_add' (unary_add' (unary_mul' (const 2) hs) (const 1))
    (unary_add' (unary_mul' (const 2) hm) (const 2))
  exact unary_mul' (count_poly hn hj hk)
    (unary_add' (unary_mul' (const 2) ha) (const 1))

end Cost

#print axioms row_length
end FPTASBoth.HardInput.CIT.Avoid
