import FPTASBoth.LA.LDLPoly
import FPTASBoth.Arithmetic

/-! Row scaling shared between the LO-PERC factor and CIT whitening. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS.KLA (sqrtLoRel)
namespace FPTASBoth.LA.LDL

variable {n : ℕ}

def scaleRows (v : Vec) (A : Mat) : Mat :=
  tabMat v.length v.length fun i j => readV v i * readM A i j

theorem scaleRows_eq (x : Fin n → ℚ) (A : Square n) :
    scaleRows (vec x) (mat A) = mat (m := n) (n := n) (fun i j => x i * A i j) := by
  simp only [scaleRows,length_vec,tabMat_eq,readV_eq,readM_eq]

def roots (τ : ℚ) (v : Vec) : Vec :=
  tab v.length fun i => sqrtLoRel (readV v i) τ

def inverseRoots (τ : ℚ) (v : Vec) : Vec :=
  tab v.length fun i =>
    if decide (0 < readV v i) then sqrtLoRel (1 / readV v i) τ else 0

theorem roots_eq (τ : ℚ) (D : Fin n → ℚ) :
    roots τ (vec D) = vec (fun i => sqrtLoRel (D i) τ) := by
  simp only [roots,length_vec,tab_eq,readV_eq]

theorem inverseRoots_eq (τ : ℚ) (D : Fin n → ℚ) :
    inverseRoots τ (vec D) =
      vec (fun i => if 0 < D i then sqrtLoRel (1 / D i) τ else 0) := by
  simp only [inverseRoots,length_vec,tab_eq,readV_eq,decide_eq_true_eq]

variable {X : Type} {e : X ↪ List Bool} {A : X → Mat} {v : X → Vec} {τ : X → ℚ}

theorem scaleRows_poly (hv : ComputableInPolyTime v e encVec)
    (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun z => scaleRows (v z) (A z)) e encMat := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hn := length_list' hv
  exact tabMat_poly (f := fun z i j => readV (v z) i * readM (A z) i j) hn hn
    (rat_mul' (readV_poly (hv.comp hz.fst') hz.snd') (readM_poly (hA.comp hz.fst') hz.snd' hj))

theorem roots_poly (ht : ComputableInPolyTime τ e encRat)
    (hv : ComputableInPolyTime v e encVec) :
    ComputableInPolyTime (fun z => roots (τ z) (v z)) e encVec := by
  have hz := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  exact tab_poly (f := fun z i => sqrtLoRel (readV (v z) i) (τ z)) (length_list' hv)
    (Arithmetic.lowerRelative (readV_poly (hv.comp hz) hi) (ht.comp hz))

theorem inverseRoots_poly (ht : ComputableInPolyTime τ e encRat)
    (hv : ComputableInPolyTime v e encVec) :
    ComputableInPolyTime (fun z => inverseRoots (τ z) (v z)) e encVec := by
  have hz := ComputableInPolyTime.fst e encUnary
  have hx := readV_poly (hv.comp hz) (ComputableInPolyTime.snd e encUnary)
  exact tab_poly (f := fun z i => if decide (0 < readV (v z) i) then
      sqrtLoRel (1 / readV (v z) i) (τ z) else 0) (length_list' hv)
    (ComputableInPolyTime.ite (rat_lt' (const 0) hx)
      (Arithmetic.lowerRelative (rat_div' (const 1) hx) (ht.comp hz)) (const 0))

#print axioms scaleRows_poly
#print axioms roots_poly
#print axioms inverseRoots_poly

end FPTASBoth.LA.LDL
