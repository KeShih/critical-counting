import FPTASBoth.Greedy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-! One greedy computation over variable size rational vectors and matrices.
Raw inputs can have short rows or missing rows. Default entries are zero. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace FPTASBoth.Greedy

abbrev encVec := encList encRat
abbrev encMat := encList encVec
abbrev encInput := encProd encUnary (encProd encVec encMat)
abbrev encNet := encProd encUnary encMat
abbrev encHistory := encList encUnary
abbrev encState := encProd encNet encHistory

variable {X : Type} {eX : X ↪ List Bool}

theorem get2Poly {K : X → Mat} {i j : X → ℕ}
    (hK : ComputableInPolyTime K eX encMat) (hi : ComputableInPolyTime i eX encUnary)
    (hj : ComputableInPolyTime j eX encUnary) :
    ComputableInPolyTime (fun x => at2 (K x) (i x) (j x)) eX encRat :=
  listGetDWithInput (listGetDWithInput hK hi []) hj 0

theorem totalPoly {n : X → ℕ} {f : X → ℕ → ℚ}
    (hn : ComputableInPolyTime n eX encUnary)
    (hf : ComputableInPolyTime (fun p : X × ℕ => f p.1 p.2) (encProd eX encUnary) encRat) :
    ComputableInPolyTime (fun x => total (n x) (f x)) eX encRat :=
  rat_sum.comp (listTabulate (g := f) hn hf)

theorem centeredPoly {x : X → Input} {i j : X → ℕ}
    (hx : ComputableInPolyTime x eX encInput)
    (hi : ComputableInPolyTime i eX encUnary)
    (hj : ComputableInPolyTime j eX encUnary) :
    ComputableInPolyTime (fun a => centered (x a) (i a) (j a)) eX encRat := by
  have h := ComputableInPolyTime.fst eX encUnary
  have hl := ComputableInPolyTime.snd eX encUnary
  have hK := hx.snd'.snd'
  have hL := hK.comp h
  have hw := listGetDWithInput (hx.snd'.fst'.comp h) hl 0
  have h' := ComputableInPolyTime.fst (encProd eX encUnary) encUnary
  have hk := ComputableInPolyTime.snd (encProd eX encUnary) encUnary
  have hw' := listGetDWithInput ((hx.snd'.fst'.comp h).comp h') hk 0
  unfold centered
  refine rat_add' (rat_sub' (rat_sub' (get2Poly hK hi hj) ?_) ?_) ?_
  · apply totalPoly hx.fst'
    exact rat_mul' hw (get2Poly hL (hi.comp h) hl)
  · apply totalPoly hx.fst'
    exact rat_mul' hw (get2Poly hL hl (hj.comp h))
  · apply totalPoly hx.fst'
    apply totalPoly (hx.fst'.comp h)
    exact rat_mul' (rat_mul' (hw.comp h') hw') (get2Poly (hL.comp h') (hl.comp h') hk)

theorem netPoly : ComputableInPolyTime net encInput encNet := by
  have hx : ComputableInPolyTime (fun x : Input => x) encInput encInput :=
    ComputableInPolyTime.id'
  have ha := ComputableInPolyTime.fst encInput encUnary
  have hb := ComputableInPolyTime.fst (encProd encInput encUnary) encUnary
  refine hx.fst'.prod (listTabulate
    (g := fun x i => (List.range x.1).map (centered x i)) hx.fst' ?_)
  exact listTabulate (g := fun p => centered p.1 p.2) ha.fst'
    (centeredPoly hb.fst' hb.snd' (ComputableInPolyTime.snd _ _))

theorem scorePoly {p : X → Net × History} {j : X → ℕ}
    (hp : ComputableInPolyTime p eX encState)
    (hj : ComputableInPolyTime j eX encUnary) :
    ComputableInPolyTime (fun x => score (p x) (j x)) eX encRat := by
  have h := ComputableInPolyTime.fst eX encUnary
  have hi := ComputableInPolyTime.snd eX encUnary
  exact rat_add' (get2Poly hp.fst'.snd' hj hj) (rat_sum.comp
    (mapWithInput (f := fun x i => 2 * at2 (p x).1.2 i (j x)) hp.snd'
      (rat_mul' (const 2) (get2Poly (hp.fst'.snd'.comp h) hi (hj.comp h)))))

theorem pickPoly : ComputableInPolyTime pick encState encUnary := by
  have hp : ComputableInPolyTime (fun p : Net × History => p) encState encState :=
    ComputableInPolyTime.id'
  have h := ComputableInPolyTime.fst (encProd encState encUnary) encUnary
  have hi := ComputableInPolyTime.snd (encProd encState encUnary) encUnary
  have hh := rat_lt' (scorePoly h.fst' hi) (scorePoly h.fst' h.snd')
  refine foldlWith_of_bounded_growth (step := update) hp (unary_range' hp.fst'.fst')
    (const 0) (ComputableInPolyTime.ite hh hi h.snd') hp.fst'.fst'.polyBounded ?_
  intro p b i hi
  have hlt := List.mem_range.mp hi
  simp only [encUnary_apply,List.length_replicate,update]
  split <;> omega

theorem stepPoly : ComputableInPolyTime (fun p : Net × History => step p.1 p.2)
    encState encHistory :=
  (cons encUnary).comp (pickPoly.prod (ComputableInPolyTime.snd _ _))

theorem step_growth (N : Net) (h : History) :
    (encHistory (step N h)).length ≤ (encHistory h).length + (2 * N.1 + 1) := by
  have hh : pick (N,h) ≤ N.1 := pick_le _
  simp only [step,encHistory,encList_cons,List.length_append,length_delimit,
    encUnary_apply,List.length_replicate]
  omega

theorem runPoly : ComputableInPolyTime (fun p : Net × ℕ => run p.1 p.2)
    (encProd encNet encUnary) encHistory := by
  have h := ComputableInPolyTime.fst encNet encUnary
  have hm := ComputableInPolyTime.snd encNet encUnary
  have hg := unary_add' (unary_mul' (const 2) h.fst') (const 1)
  have hr := iterateWith_of_bounded_growth (step := step) h hm (const []) stepPoly
    hg.polyBounded (fun p l => step_growth p.1 l)
  exact ComputableInPolyTime.ite (unary_lt' (const 0) h.fst')
    ((listReverse encUnary).comp hr) (const [])

theorem solvePoly : ComputableInPolyTime (fun p : Input × ℕ => solve p.1 p.2)
    (encProd encInput encUnary) encHistory :=
  runPoly.comp ((netPoly.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))

#print axioms pickPoly
#print axioms step_growth
#print axioms runPoly
#print axioms solvePoly
end FPTASBoth.Greedy
