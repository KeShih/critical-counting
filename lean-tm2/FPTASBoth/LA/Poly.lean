import FPTASBoth.LA.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Uniform polynomial-time computation over ragged lists of binary rationals.
Only explicit dimensions and indices use unary. Each rule takes the computations
of the arguments from a common input, so nested operations compose directly. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace FPTASBoth.LA

abbrev encVec := encList encRat
abbrev encMat := encList encVec

variable {X : Type} {e : X ↪ List Bool}
  {x y : X → Vec} {A B : X → Mat} {m n p i j : X → ℕ} {c : X → ℚ}

theorem readV_poly (hx : ComputableInPolyTime x e encVec)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun z => readV (x z) (i z)) e encRat :=
  listGetDWithInput hx hi 0

theorem row_poly (hA : ComputableInPolyTime A e encMat)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun z => row (A z) (i z)) e encVec :=
  listGetDWithInput hA hi []

theorem readM_poly (hA : ComputableInPolyTime A e encMat)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun z => readM (A z) (i z) (j z)) e encRat :=
  readV_poly (row_poly hA hi) hj

theorem tab_poly {f : X → ℕ → ℚ} (hn : ComputableInPolyTime n e encUnary)
    (hf : ComputableInPolyTime (fun z : X × ℕ => f z.1 z.2)
      (encProd e encUnary) encRat) :
    ComputableInPolyTime (fun z => tab (n z) (f z)) e encVec :=
  listTabulate (g := f) hn hf

theorem sumQ_poly {f : X → ℕ → ℚ} (hn : ComputableInPolyTime n e encUnary)
    (hf : ComputableInPolyTime (fun z : X × ℕ => f z.1 z.2)
      (encProd e encUnary) encRat) :
    ComputableInPolyTime (fun z => sumQ (n z) (f z)) e encRat :=
  rat_sum.comp (tab_poly (f := f) hn hf)

theorem tabMat_poly {f : X → ℕ → ℕ → ℚ}
    (hm : ComputableInPolyTime m e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hf : ComputableInPolyTime (fun z : (X × ℕ) × ℕ => f z.1.1 z.1.2 z.2)
      (encProd (encProd e encUnary) encUnary) encRat) :
    ComputableInPolyTime (fun z => tabMat (m z) (n z) (f z)) e encMat :=
  listTabulate (g := fun z i => tab (n z) (f z i)) hm
    (tab_poly (f := fun z : X × ℕ => f z.1 z.2) (hn.comp (ComputableInPolyTime.fst e encUnary)) hf)

theorem tabLike_poly {f : X → ℕ → ℕ → ℚ} (hA : ComputableInPolyTime A e encMat)
    (hf : ComputableInPolyTime (fun z : (X × ℕ) × ℕ => f z.1.1 z.1.2 z.2)
      (encProd (encProd e encUnary) encUnary) encRat) :
    ComputableInPolyTime (fun z => tabLike (A z) (f z)) e encMat := by
  have hr := row_poly (hA.comp (ComputableInPolyTime.fst e encUnary))
    (ComputableInPolyTime.snd e encUnary)
  exact listTabulate (g := fun z i => tab (row (A z) i).length (f z i)) (length_list' hA)
    (tab_poly (f := fun z : X × ℕ => f z.1 z.2) (length_list' hr) hf)

theorem zeroVec_poly (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun z => zeroVec (n z)) e encVec :=
  tab_poly (f := fun _ _ => 0) hn (const 0)

theorem zeroMat_poly (hm : ComputableInPolyTime m e encUnary)
    (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun z => zeroMat (m z) (n z)) e encMat :=
  tabMat_poly (f := fun _ _ _ => 0) hm hn (const 0)

theorem unitVec_poly (hn : ComputableInPolyTime n e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun z => unitVec (n z) (j z)) e encVec := by
  have ht := (ComputableInPolyTime.snd e encUnary).decide_eq'
    (hj.comp (ComputableInPolyTime.fst e encUnary))
  exact tab_poly (f := fun z i => if decide (i = j z) then 1 else 0) hn
    (ComputableInPolyTime.ite ht (const 1) (const 0))

theorem ident_poly (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun z => ident (n z)) e encMat := by
  have ht := (ComputableInPolyTime.fst (encProd e encUnary) encUnary).snd'.decide_eq'
    (ComputableInPolyTime.snd (encProd e encUnary) encUnary)
  exact tabMat_poly (f := fun _ i j => if decide (i = j) then 1 else 0) hn hn
    (ComputableInPolyTime.ite ht (const 1) (const 0))

theorem col_poly (hA : ComputableInPolyTime A e encMat)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun z => col (A z) (j z)) e encVec := by
  have hz := ComputableInPolyTime.fst e encUnary
  exact tab_poly (f := fun z i => readM (A z) i (j z)) (length_list' hA)
    (readM_poly (hA.comp hz) (ComputableInPolyTime.snd e encUnary) (hj.comp hz))

theorem transpose_poly (hn : ComputableInPolyTime n e encUnary)
    (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => transpose (n z) (A z)) e encMat := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  exact tabMat_poly (f := fun z i j => readM (A z) j i) hn (length_list' hA)
    (readM_poly (hA.comp hz.fst') (ComputableInPolyTime.snd _ _) hz.snd')

theorem addVec_poly (hx : ComputableInPolyTime x e encVec)
    (hy : ComputableInPolyTime y e encVec) :
    ComputableInPolyTime (fun z => addVec (x z) (y z)) e encVec := by
  have hz := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  exact tab_poly (f := fun z i => readV (x z) i + readV (y z) i) (length_list' hx)
    (rat_add' (readV_poly (hx.comp hz) hi) (readV_poly (hy.comp hz) hi))

theorem subVec_poly (hx : ComputableInPolyTime x e encVec)
    (hy : ComputableInPolyTime y e encVec) :
    ComputableInPolyTime (fun z => subVec (x z) (y z)) e encVec := by
  have hz := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  exact tab_poly (f := fun z i => readV (x z) i - readV (y z) i) (length_list' hx)
    (rat_sub' (readV_poly (hx.comp hz) hi) (readV_poly (hy.comp hz) hi))

theorem scaleVec_poly (hc : ComputableInPolyTime c e encRat)
    (hx : ComputableInPolyTime x e encVec) :
    ComputableInPolyTime (fun z => scaleVec (c z) (x z)) e encVec := by
  have hz := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  exact tab_poly (f := fun z i => c z * readV (x z) i) (length_list' hx)
    (rat_mul' (hc.comp hz) (readV_poly (hx.comp hz) hi))

theorem add_poly (hA : ComputableInPolyTime A e encMat)
    (hB : ComputableInPolyTime B e encMat) :
    ComputableInPolyTime (fun z => add (A z) (B z)) e encMat := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  exact tabLike_poly (f := fun z i j => readM (A z) i j + readM (B z) i j) hA
    (rat_add' (readM_poly (hA.comp hz.fst') hz.snd' hj)
      (readM_poly (hB.comp hz.fst') hz.snd' hj))

theorem sub_poly (hA : ComputableInPolyTime A e encMat)
    (hB : ComputableInPolyTime B e encMat) :
    ComputableInPolyTime (fun z => sub (A z) (B z)) e encMat := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  exact tabLike_poly (f := fun z i j => readM (A z) i j - readM (B z) i j) hA
    (rat_sub' (readM_poly (hA.comp hz.fst') hz.snd' hj)
      (readM_poly (hB.comp hz.fst') hz.snd' hj))

theorem scale_poly (hc : ComputableInPolyTime c e encRat)
    (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => scale (c z) (A z)) e encMat := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  exact tabLike_poly (f := fun z i j => c z * readM (A z) i j) hA
    (rat_mul' (hc.comp hz.fst') (readM_poly (hA.comp hz.fst') hz.snd' hj))

theorem dot_poly (hx : ComputableInPolyTime x e encVec)
    (hy : ComputableInPolyTime y e encVec) :
    ComputableInPolyTime (fun z => dot (x z) (y z)) e encRat := by
  have hz := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  exact sumQ_poly (f := fun z i => readV (x z) i * readV (y z) i) (length_list' hx)
    (rat_mul' (readV_poly (hx.comp hz) hi) (readV_poly (hy.comp hz) hi))

theorem outer_poly (hx : ComputableInPolyTime x e encVec)
    (hy : ComputableInPolyTime y e encVec) :
    ComputableInPolyTime (fun z => outer (x z) (y z)) e encMat := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  exact tabMat_poly (f := fun z i j => readV (x z) i * readV (y z) j)
    (length_list' hx) (length_list' hy)
    (rat_mul' (readV_poly (hx.comp hz.fst') hz.snd') (readV_poly (hy.comp hz.fst') hj))

theorem mulVec_poly (hA : ComputableInPolyTime A e encMat)
    (hx : ComputableInPolyTime x e encVec) :
    ComputableInPolyTime (fun z => mulVec (A z) (x z)) e encVec := by
  have hz := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  exact tab_poly (f := fun z i => dot (row (A z) i) (x z)) (length_list' hA)
    (dot_poly (row_poly (hA.comp hz) hi) (hx.comp hz))

theorem mul_poly (hp : ComputableInPolyTime p e encUnary)
    (hA : ComputableInPolyTime A e encMat) (hB : ComputableInPolyTime B e encMat) :
    ComputableInPolyTime (fun z => mul (p z) (A z) (B z)) e encMat := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  exact tabMat_poly (f := fun z i j => dot (row (A z) i) (col (B z) j)) (length_list' hA) hp
    (dot_poly (row_poly (hA.comp hz.fst') hz.snd') (col_poly (hB.comp hz.fst') hj))

/-- Single-input certificate. The first field is the number of columns of B. -/
theorem mul_raw :
    ComputableInPolyTime (fun z : ℕ × Mat × Mat => mul z.1 z.2.1 z.2.2)
      (encProd encUnary (encProd encMat encMat)) encMat := by
  have hz := ComputableInPolyTime.snd encUnary (encProd encMat encMat)
  exact mul_poly (ComputableInPolyTime.fst encUnary (encProd encMat encMat)) hz.fst' hz.snd'

theorem mulVec_raw :
    ComputableInPolyTime (fun z : Mat × Vec => mulVec z.1 z.2)
      (encProd encMat encVec) encVec :=
  mulVec_poly (ComputableInPolyTime.fst encMat encVec) (ComputableInPolyTime.snd encMat encVec)

theorem dot_raw :
    ComputableInPolyTime (fun z : Vec × Vec => dot z.1 z.2)
      (encProd encVec encVec) encRat :=
  dot_poly (ComputableInPolyTime.fst encVec encVec) (ComputableInPolyTime.snd encVec encVec)

#print axioms mul_raw
#print axioms mulVec_raw
#print axioms dot_raw
#print axioms readM_poly
#print axioms transpose_poly
#print axioms add_poly
#print axioms dot_poly
#print axioms mulVec_poly
#print axioms mul_poly

end FPTASBoth.LA
