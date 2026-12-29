import FPTASBoth.HardKeys
import FPTASBoth.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-! One raw key type for all graph sizes. Letters use the same positions in
KEnum.lettersQ as the materialized table rows. Empty reports retain their slot. -/

open Turing.MultiTapeTM
open CritFPTAS (Letter MoveType TrialReport TKey)
namespace FPTASBoth.HardInput.Keys

variable {d n B : ℕ}

abbrev Move := Option ℕ × ℕ
abbrev Reading := ℕ × Option Move
abbrev Key := ℕ × Option ℕ × ℕ × ℕ × List (List Reading)

abbrev encMove : Move ↪ List Bool := encProd (encSilentOption encUnary) encUnary
abbrev encReading : Reading ↪ List Bool := encProd encUnary (encSilentOption encMove)
abbrev encKey : Key ↪ List Bool :=
  encProd encUnary (encProd (encSilentOption encUnary) (encProd encUnary
    (encProd encUnary (encList (encList encReading)))))

def packLetter (ℓ : Letter d) : ℕ := (CritFPTAS.KEnum.lettersQ d).idxOf ℓ

def packMove (m : MoveType (Fin n) d) : Move := (m.1.map Fin.val, packLetter m.2)

def packReading (a : Fin n × Option (MoveType (Fin n) d)) : Reading :=
  (a.1.val, a.2.map packMove)

def packReport (a : TrialReport (Fin n) d) : List Reading := a.map packReading

def packKey (κ : TKey (Fin n) d) : Key :=
  (κ.1, κ.2.1.map Fin.val, κ.2.2.1.val, packLetter κ.2.2.2.1, κ.2.2.2.2.map packReport)

/-- A fixed graph-independent polynomial in a shared upper bound for n, the
trial count and the size of κ. Each option costs at most one extra bit. -/
def keyWidth (b : ℕ) : ℕ :=
  8 * b + 6 + b * (2 * (b * (2 * (5 * b + 5) + 1)) + 1)

private theorem letter_bound (hd : trials d ≤ B) (ℓ : Letter d) :
    packLetter ℓ ≤ B := by
  have h := List.idxOf_lt_length_of_mem (CritFPTAS.KEnum.mem_lettersQ d ℓ)
  rw [CritFPTAS.KEnum.length_lettersQ] at h
  unfold trials at hd
  unfold packLetter
  omega

private theorem tail_bound (hn : n ≤ B) (p : Option (Fin n)) :
    (encSilentOption encUnary (p.map Fin.val)).length ≤ B + 1 := by
  cases p with
  | none => exact Nat.zero_le _
  | some x =>
    simp only [Option.map_some, encSilentOption_some, List.length_cons,
      encUnary_apply, List.length_replicate]
    exact Nat.add_le_add_right (x.isLt.le.trans hn) 1

private theorem move_bound (hn : n ≤ B) (hd : trials d ≤ B) (o : Option (MoveType (Fin n) d)) :
    (encSilentOption encMove (o.map packMove)).length ≤ 3 * B + 4 := by
  cases o with
  | none => exact Nat.zero_le _
  | some m =>
    have ht := tail_bound hn m.1
    have hl := letter_bound hd m.2
    simp only [Option.map_some, encSilentOption_some, List.length_cons, encMove, packMove,
      length_encProd, encUnary_apply, List.length_replicate]
    omega

private theorem reading_bound (hn : n ≤ B) (hd : trials d ≤ B)
    (x : Fin n × Option (MoveType (Fin n) d)) :
    (encReading (packReading x)).length ≤ 5 * B + 5 := by
  have ho := move_bound hn hd x.2
  have hv := x.1.isLt.le.trans hn
  simp only [encReading, packReading, length_encProd, encUnary_apply, List.length_replicate]
  omega

/-- The count premise is essential even when the total report length is zero. -/
theorem key_bound (hn : n ≤ B) (hd : trials d ≤ B) (κ : TKey (Fin n) d)
    (hk : κ.size ≤ B) (hc : κ.2.2.2.2.length = trials d) :
    (encKey (packKey κ)).length ≤ keyWidth B := by
  unfold CritFPTAS.TKey.size at hk
  have ht : κ.1 ≤ B := by omega
  have hm : (κ.2.2.2.2.map List.length).sum ≤ B := by omega
  have hrep : (encList (encList encReading) (κ.2.2.2.2.map packReport)).length ≤
      B * (2 * (B * (2 * (5 * B + 5) + 1)) + 1) := by
    refine BitLength.framed (encList encReading) (n := B)
      (b := B * (2 * (5 * B + 5) + 1)) ?_ ?_
    · rw [List.length_map, hc]
      exact hd
    intro ys hys
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hys
    have hlen : xs.length ≤ (κ.2.2.2.2.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hxs)
    refine BitLength.framed encReading (n := B) (b := 5 * B + 5) ?_ ?_
    · rw [packReport, List.length_map]
      exact hlen.trans hm
    intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact reading_bound hn hd a
  have hp := tail_bound hn κ.2.1
  have hv := κ.2.2.1.isLt.le.trans hn
  have hl := letter_bound hd κ.2.2.2.1
  simp only [encKey, packKey, keyWidth, length_encProd, encUnary_apply, List.length_replicate]
  omega

theorem keyWidth_poly {A : Type} {L b : A → ℕ} (h : PolyBounded L b) :
    PolyBounded L (fun a => keyWidth (b a)) := by
  have h1 := ((PolyBounded.const 5).mul h).add (.const 5)
  have h2 := h.mul (((PolyBounded.const 2).mul h1).add (.const 1))
  have h3 := h.mul (((PolyBounded.const 2).mul h2).add (.const 1))
  exact (((PolyBounded.const 8).mul h).add (.const 6)).add h3

#print axioms key_bound
#print axioms keyWidth_poly
end FPTASBoth.HardInput.Keys
