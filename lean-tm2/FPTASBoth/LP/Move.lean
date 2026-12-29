import FPTASBoth.HardTurn
import FPTASBoth.Arithmetic
import FPTASBoth.LA.Mirror
import CritFPTAS.lopercFinal

/-! The rounded update of a point is a map over pairs of corresponding
matrices. All three sums in the squared norm use exact rational addition. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.LOPerc
namespace FPTASBoth.HardInput.Store.LP

abbrev Point := List Mat
abbrev encPoint : Point ↪ List Bool := encList encM
variable {n t d : ℕ} {o : ObjRepT (Fin n) d}

def point (x : Pt o t) : Point := List.ofFn fun i => LA.mat (x i)

def normRow (v : Vec) := (v.map fun q => q*q).sum
def normMat (A : Mat) := (A.map normRow).sum
def normSq (x : Point) := (x.map normMat).sum

theorem normSq_eq (x : Pt o t) :
    normSq (point x) = nrm2 o t x := by
  simp only [normSq,point,map_array,Fin.sum_ofFn,normMat,LA.mat,normRow,LA.vec,nrm2]

theorem normSq_poly : ComputableInPolyTime normSq encPoint encRat := by
  have h : ComputableInPolyTime (fun q : ℚ => q) encRat encRat := ComputableInPolyTime.id'
  have hv : ComputableInPolyTime normRow encV encRat :=
    rat_sum.comp (ComputableInPolyTime.map (rat_mul' h h))
  have hm : ComputableInPolyTime normMat encM encRat :=
    rat_sum.comp (ComputableInPolyTime.map hv)
  exact rat_sum.comp (ComputableInPolyTime.map hm)

def move (ρ : ℚ) (N : ℕ) (x a : Point) : Point :=
  let κ := ρ / KLA.sqrtLoRel (normSq a) (1/2)
  (x.zip a).map fun p => LA.shrinkRound 0 N (LA.add p.1 (LA.scale κ p.2))

theorem move_eq (ρ : ℚ) (N : ℕ) (x a : Pt o t) :
    move ρ N (point x) (point a) = point (stepQ o t ρ N x a) := by
  have hz : (point x).zip (point a) =
      List.ofFn (fun i => (LA.mat (x i), LA.mat (a i))) := by
    apply List.ext_getElem
    · simp [point]
    · intros; simp [point]
  simp only [move,hz,map_array,normSq_eq,LA.scale_eq,LA.add_eq,LA.shrinkRound_eq]
  rfl

section Poly
variable {X : Type} {e : X ↪ List Bool} {ρ : X → ℚ} {N : X → ℕ} {x a : X → Point}

theorem move_poly (hr : ComputableInPolyTime ρ e encRat)
    (hn : ComputableInPolyTime N e encNat) (hx : ComputableInPolyTime x e encPoint)
    (ha : ComputableInPolyTime a e encPoint) :
    ComputableInPolyTime (fun p => move (ρ p) (N p) (x p) (a p)) e encPoint := by
  have hl : ComputableInPolyTime (fun z => KLA.sqrtLoRel (normSq (a z)) (1/2)) e encRat :=
    Arithmetic.lowerRelative (normSq_poly.comp ha) (ComputableInPolyTime.const (1/2))
  have hc := rat_div' hr hl
  have hz := (ComputableInPolyTime.zip encM encM).comp (hx.prod ha)
  have hp := ComputableInPolyTime.fst (encProd encRat encNat) (encProd encM encM)
  have hq := ComputableInPolyTime.snd (encProd encRat encNat) (encProd encM encM)
  have h := mapWith (LA.shrinkRound_poly (ComputableInPolyTime.const 0) hp.snd'
    (LA.add_poly hq.fst' (LA.scale_poly hp.fst' hq.snd'))) (hc.prod hn) hz
  exact h

end Poly
end FPTASBoth.HardInput.Store.LP
