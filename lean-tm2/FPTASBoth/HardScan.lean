import FPTASBoth.Chunks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

/-! Parse edge lists, reading symbols from the right. Digits are accumulated in
little-endian order. At every comma inside an edge the right endpoint moves to
a second buffer. The opening bracket commits the pair and clears both buffers.
The rightmost comma instead saves the precision, and the leftmost one leaves
empty buffers for the final unary word. -/

open Computability Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace FPTASBoth.HardInput

abbrev Edge := ℕ × ℕ
abbrev Data := ℕ × List Edge × ℕ
abbrev State := ((List Bool × List Bool) × Bool × ℕ) × List Edge

abbrev encEdge : Edge ↪ List Bool := encProd encNat encNat
abbrev encData : Data ↪ List Bool := encProd encUnary (encProd (encList encEdge) encUnary)
abbrev encState : State ↪ List Bool :=
  encProd (encProd (encProd encBits encBits) (encProd encBool encUnary)) (encList encEdge)

def st (d e : List Bool) (seen : Bool) (m : ℕ) (es : List Edge) : State :=
  (((d,e), seen,m),es)

def initial : State := st [] [] false 0 []

def isDigit : Γ' → Bool
  | .bit _ => true
  | _ => false

def isBra : Γ' → Bool
  | .bra => true
  | _ => false

def isComma : Γ' → Bool
  | .comma => true
  | _ => false

def feed (s : State) (c : Γ') : State :=
  let d := s.1.1.1
  let e := s.1.1.2
  let seen := s.1.2.1
  let m := s.1.2.2
  if isDigit c then st (sectionΓ'Bool c :: d) e seen m s.2
  else if isBra c then st [] [] seen m ((ofBits d, ofBits e) :: s.2)
  else if isComma c then
    if seen then st [] d true m s.2 else st [] [] true d.length s.2
  else s

def scan (l : List Γ') : State := l.reverse.foldl feed initial
def finish (s : State) : Data := (s.1.1.1.length,s.2,s.1.2.2)

theorem scan_cons (a : Γ') (l : List Γ') : scan (a :: l) = feed (scan l) a := by
  unfold scan
  rw [List.reverse_cons, List.foldl_append] <;> rfl

/-- The weighting of the two buffers pays for framing the decoded pair. -/
theorem length_st (d e : List Bool) (seen : Bool) (m : ℕ) (es : List Edge) :
    (encState (st d e seen m es)).length =
      8 * d.length + 4 * e.length + 2 * m + 13 + (encList encEdge es).length := by
  simp only [st, encState, length_encProd, encBits_apply, encBool_apply,
    List.length_singleton, encUnary_apply, List.length_replicate]
  omega

theorem feed_growth (s : State) (c : Γ') :
    (encState (feed s c)).length ≤ (encState s).length + 8 := by
  rcases s with ⟨⟨⟨d,e⟩,seen,m⟩,es⟩
  change (encState (feed (st d e seen m es) c)).length ≤
    (encState (st d e seen m es)).length + 8
  cases c with
  | blank => exact Nat.le_add_right (encState (st d e seen m es)).length 8
  | ket => exact Nat.le_add_right (encState (st d e seen m es)).length 8
  | bit b =>
    change (encState (st (b::d) e seen m es)).length ≤ _
    rw [length_st, length_st, List.length_cons]
    omega
  | bra =>
    change (encState (st [] [] seen m ((ofBits d, ofBits e) :: es))).length ≤ _
    rw [length_st, length_st, encList_cons, List.length_append, length_delimit]
    have hd := length_encNat_ofBits_le d
    have he := length_encNat_ofBits_le e
    simp only [encEdge, length_encProd, List.length_nil]
    omega
  | comma =>
    cases seen with
    | false =>
      change (encState (st [] [] true d.length es)).length ≤ _
      rw [length_st, length_st]
      simp only [List.length_nil]
      omega
    | true =>
      change (encState (st [] d true m es)).length ≤ _
      rw [length_st, length_st]
      simp only [List.length_nil]
      omega

theorem feed_poly :
    ComputableInPolyTime (fun p : State × Γ' => feed p.1 p.2)
      (encProd encState Chunks.encSym) encState := by
  have hs := ComputableInPolyTime.fst encState Chunks.encSym
  have hc := ComputableInPolyTime.snd encState Chunks.encSym
  have hd := hs.fst'.fst'.fst'
  have he := hs.fst'.fst'.snd'
  have hv := hs.fst'.snd'.fst'
  have hm := hs.fst'.snd'.snd'
  have hl := hs.snd'
  have hnil : ComputableInPolyTime (fun _ : State × Γ' => ([] : List Bool))
      (encProd encState Chunks.encSym) encBits := const []
  have ht : ComputableInPolyTime (fun _ : State × Γ' => true)
      (encProd encState Chunks.encSym) encBool := const true
  have htest (q : Γ' → Bool) :=
    (of_finite (encIn := Chunks.encSym) (encOut := encBool) q).comp hc
  have hnew := bitsCons (htest sectionΓ'Bool) hd
  have hpair := (bitsToNat.comp hd).prod (bitsToNat.comp he)
  have hmore := (ComputableInPolyTime.cons encEdge).comp (hpair.prod hl)
  have hbit := ((hnew.prod he).prod (hv.prod hm)).prod hl
  have hbra := ((hnil.prod hnil).prod (hv.prod hm)).prod hmore
  have hsep := ((hnil.prod hd).prod (ht.prod hm)).prod hl
  have hlast := ((hnil.prod hnil).prod (ht.prod (length_bits.comp hd))).prod hl
  exact ComputableInPolyTime.ite (htest isDigit) hbit
    (ComputableInPolyTime.ite (htest isBra) hbra
      (ComputableInPolyTime.ite (htest isComma) (ComputableInPolyTime.ite hv hsep hlast) hs))

theorem scan_poly {α : Type} (e : α → List Γ') (he : Function.Injective e) :
    ComputableInPolyTime (fun x => scan (e x)) (packed e he) encState :=
  foldl_of_bounded_growth (encA := Chunks.encSym) (list := fun x => (e x).reverse)
    (init := fun _ => initial) (step := feed)
    (Chunks.reverse_poly e he) (const initial) feed_poly feed_growth

theorem finish_poly : ComputableInPolyTime finish encState encData := by
  have hp := ComputableInPolyTime.id' (encIn := encState)
  exact (length_bits.comp hp.fst'.fst'.fst').prod (hp.snd'.prod hp.fst'.snd'.snd')

end FPTASBoth.HardInput

