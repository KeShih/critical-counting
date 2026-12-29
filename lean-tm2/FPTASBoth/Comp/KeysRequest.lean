import FPTASBoth.Comp.KeysDecode

/-! Enumerate every request label, including the empty label. The product
over q columns of the ordered alphabet has precisely the order of funsL. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem)
open CritFPTAS.MSATab (funsL reqLabsL decodeC)
namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.EKeys
open Problem
open CritFPTAS.KEnum (listProd)

def words (d q : ℕ) :=
  (funsL (List.finRange (d+2)) q).map fun f => (List.ofFn f).map Fin.val

theorem words_eq (d q : ℕ) :
    words d q = listProd (List.replicate q (List.range (d+2))) := by
  induction q with
  | zero => simp [words,funsL,listProd]
  | succ q ih =>
    rw [List.replicate_succ,listProd,← ih]
    simp only [words,funsL,List.map_flatMap,List.map_map,Function.comp_def]
    rw [← finRange_eq,List.flatMap_map]
    apply List.flatMap_congr
    intro a _
    apply List.map_congr_left
    intro f _
    simp [List.ofFn_succ]

section
variable {d n : ℕ} (P : DirectedProblem (Fin n) d) (x : Context n)

def requestTrial (Q : ℕ) :=
  (reqLabsL Q d).map fun y =>
    if y.1.val = 0 then [] else decodeC P x.1 x.2 (List.ofFn y.2)

theorem request_length (Q : ℕ) (t : List (Fin n)) (ht : t ∈ requestTrial P x Q) :
    t.length ≤ Q + 1 := by
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp ht
  split
  · simp
  exact (decode_length P x (List.ofFn y.2)).trans
    (by rw [List.length_ofFn]; exact Nat.succ_le_succ (Nat.le_of_lt_succ y.1.isLt))

end

section
variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A} {n : E → ℕ} {d : ℕ}
    {P : ∀ z, DirectedProblem (Fin (n z)) d} {x : ∀ z, Context (n z)}
    {Q q : E → ℕ}

theorem words_realize (d : ℕ) (hq : Realize e ρ encUnary q)
    (hb : PolyBounded (fun z => (e (ρ z)).length) (fun z => (d + 2) ^ q z)) :
    Realize e ρ encSupport (fun z => words d (q z)) := by
  have hl : Realize e ρ encSupport (fun z => List.replicate (q z) (List.range (d+2))) := by
    obtain ⟨p,hp,he⟩ := hq
    exact ⟨_,ComputableInPolyTime.replicate hp (const (List.range (d+2))),
      fun z => congrArg (fun k => List.replicate k (List.range (d+2))) (he z)⟩
  simp only [words_eq]
  refine productRealize (D := fun _ => d+2) hl (fun _ => by omega) ?_
    (by simpa only [List.length_replicate] using hb)
  intro z t ht
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp ht
  simp

theorem decoded_realize (hr : Realize e ρ encRaw (fun z => Problem.pack (P z)))
    (hx : Realize e ρ encDart (fun z => dart (x z)))
    (hq : Realize e ρ encUnary q)
    (hb : PolyBounded (fun z => (e (ρ z)).length) (fun z => (d + 2) ^ q z)) :
    Realize e ρ encSupport (fun z =>
      (funsL (List.finRange (d+2)) (q z)).map fun f =>
        (if q z = 0 then [] else decodeC (P z) (x z).1 (x z).2 (List.ofFn f)).map Fin.val) := by
  let fs (z : E) := funsL (List.finRange (d+2)) (q z)
  refine mapEnc (α := fun z => Fin (q z) → Fin (d+2)) (l := fs)
    (fun _ f => (List.ofFn f).map Fin.val)
    (fun z f => (if q z = 0 then [] else decodeC (P z) (x z).1 (x z).2 (List.ofFn f)).map Fin.val)
    (words_realize d hq hb) ?_
  let I := Σ z : E, {f // f ∈ fs z}
  let π (a : I) := a.1
  let w (a : I) := List.ofFn a.2.val
  let u (a : I) := (w a).map Fin.val
  have ht := decode_realize (n := n ∘ π) (P := fun a => P (π a)) (x := fun a => x (π a))
    (w := w) (hr.extend (c := encVertices) π u) (hx.extend π u)
    ⟨_,ComputableInPolyTime.snd e encVertices,fun _ => rfl⟩
  obtain ⟨p,hp,he⟩ := ht
  obtain ⟨f,hf,hf'⟩ := hq
  refine ⟨_,ite_decide ((hf.comp (ComputableInPolyTime.fst e encVertices)).decide_eq'
    (const 0)) (const []) hp,fun a => ?_⟩
  change (if f (ρ a.1) = 0 then [] else p (ρ a.1,u a)) = _
  rw [hf',show p (ρ a.1,u a) = _ from he a]
  dsimp only
  by_cases h : q a.1 = 0
  · rw [if_pos h,if_pos h] <;> rfl
  · rw [if_neg h,if_neg h] <;> rfl

theorem request_realize (hr : Realize e ρ encRaw (fun z => Problem.pack (P z)))
    (hx : Realize e ρ encDart (fun z => dart (x z)))
    (hQ : Realize e ρ encUnary Q)
    (hb : Realize e ρ encUnary (fun z => (d + 2) ^ Q z)) :
    Realize e ρ encSupport (fun z => (requestTrial (P z) (x z) (Q z)).map (List.map Fin.val)) := by
  have hl : Realize e ρ encVertices (fun z => (List.finRange (Q z + 1)).map Fin.val) := by
    obtain ⟨f,hf,he⟩ := hQ
    refine ⟨_,unary_range' (unary_add' hf (const 1)),fun z => ?_⟩
    change List.range (f (ρ z)+1) = (List.finRange (Q z + 1)).map Fin.val
    rw [he,finRange_eq]
  simp only [requestTrial,reqLabsL,List.map_flatMap,List.map_map,Function.comp_def]
  refine flatEnc (α := fun z => Fin (Q z+1)) (l := fun z => List.finRange (Q z+1))
    (fun _ j => j.val) (fun z j => (funsL (List.finRange (d+2)) j.val).map fun f =>
      (if j.val = 0 then [] else decodeC (P z) (x z).1 (x z).2 (List.ofFn f)).map Fin.val) hl ?_
  let I := Σ z : E, {j // j ∈ List.finRange (Q z+1)}
  let π (a : I) := a.1
  let q' (a : I) := a.2.val.val
  have hw := (hb.extend (c := encUnary) π q').unaryAmount
  exact decoded_realize (n := n ∘ π) (P := fun a => P (π a)) (x := fun a => x (π a))
    (q := q') (hr.extend π q') (hx.extend π q')
    ⟨_,ComputableInPolyTime.snd e encUnary,fun _ => rfl⟩
    (hw.mono fun a => Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ a.2.val.isLt))
end

#print axioms words_realize
#print axioms request_realize
end FPTASBoth.HardInput.Store.CompAlg.MixRow.EKeys
