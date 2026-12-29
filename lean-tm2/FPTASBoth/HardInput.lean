import FPTASBoth.HardScan
import FPTASBoth.NatBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-! Correctness for the actual hard-core input encoding. There is no promise on
the edge list, its labels, or the two unary parameters. -/

open Computability Turing.MultiTapeTM

namespace FPTASBoth.HardInput

variable {l : List Γ'} {e : List Bool} {seen : Bool} {m : ℕ} {es : List Edge}

theorem scan_digits (w : List Bool) (h : scan l = st [] e seen m es) :
    scan (w.map Γ'.bit ++ l) = st w e seen m es := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    rw [List.map_cons, List.cons_append, scan_cons, ih] <;> rfl

theorem scan_binary (n : ℕ) (h : scan l = st [] e seen m es) :
    scan (CritFPTAS.encNat n ++ l) = st n.bits e seen m es := by
  rw [binary_digits]
  exact scan_digits _ h

theorem scan_unary (n : ℕ) (h : scan l = st [] e seen m es) :
    scan (CritFPTAS.encUnary n ++ l) = st (List.replicate n true) e seen m es := by
  simpa only [CritFPTAS.encUnary, List.map_replicate] using
    scan_digits (List.replicate n true) h

theorem scan_precision (m : ℕ) :
    scan (Γ'.comma :: CritFPTAS.encUnary m) = st [] [] true m [] := by
  have h := scan_unary m (show scan [] = st [] [] false 0 [] from rfl)
  rw [List.append_nil] at h
  rw [scan_cons, h]
  change st [] [] true (List.replicate m true).length [] = _
  rw [List.length_replicate]

theorem scan_sep (d : List Bool) (h : scan l = st d e true m es) :
    scan (Γ'.comma :: l) = st [] d true m es := by
  rw [scan_cons, h] <;> rfl

def block (a : Edge) : List Γ' :=
  [Γ'.bra] ++ CritFPTAS.encNat a.1 ++ [Γ'.comma] ++ CritFPTAS.encNat a.2 ++ [Γ'.ket]

theorem scan_block (a : Edge) (h : scan l = st [] [] true m es) :
    scan (block a ++ l) = st [] [] true m (a :: es) := by
  have hk : scan (Γ'.ket :: l) = st [] [] true m es := by
    rw [scan_cons, h] <;> rfl
  have hpair := scan_binary a.1 (scan_sep _ (scan_binary a.2 hk))
  simp only [block, List.append_assoc, List.cons_append, List.nil_append]
  rw [scan_cons, hpair]
  change st [] [] true m ((ofBits a.1.bits,ofBits a.2.bits) :: es) = _
  rw [ofBits_bits, ofBits_bits]

theorem scan_edges (es : List Edge) (m : ℕ) :
    scan (es.flatMap block ++ Γ'.comma :: CritFPTAS.encUnary m) = st [] [] true m es := by
  induction es with
  | nil => exact scan_precision m
  | cons a es ih =>
    rw [List.flatMap_cons, List.append_assoc]
    exact scan_block a ih

theorem scan_input (x : CritFPTAS.FPTASInput) :
    scan (CritFPTAS.inputEnc x) = st (List.replicate x.n true) [] true x.m x.edges := by
  change scan (CritFPTAS.encUnary x.n ++ [Γ'.comma] ++ x.edges.flatMap block ++
    [Γ'.comma] ++ CritFPTAS.encUnary x.m) = _
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  exact scan_unary x.n (scan_sep [] (scan_edges x.edges x.m))

theorem parse_correct (x : CritFPTAS.FPTASInput) :
    finish (scan (CritFPTAS.inputEnc x)) = (x.n,x.edges,x.m) := by
  rw [scan_input]
  simp only [finish, st, List.length_replicate]

/-- One machine reads every graph instance and preserves the input exactly. -/
theorem parsePoly :
    ComputableInPolyTime (fun x : CritFPTAS.FPTASInput => (x.n,x.edges,x.m))
      (packed CritFPTAS.inputEnc CritFPTAS.inputEnc_injective)
      (encProd encUnary (encProd (encList (encProd encNat encNat)) encUnary)) := by
  have h := finish_poly.comp (scan_poly CritFPTAS.inputEnc CritFPTAS.inputEnc_injective)
  exact h.of_enc_eq (fun x => congrArg encData (parse_correct x).symm)

#print axioms parsePoly

end FPTASBoth.HardInput

