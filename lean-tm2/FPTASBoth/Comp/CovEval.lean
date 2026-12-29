import FPTASBoth.HardMergeRead
import FPTASBoth.Loop

/-! The shared aggregate in the rational objective evaluator. The two widths
and the number of layers are independent. All terminal vectors use the same
aggregate and each entry in the objective keeps its original occurrence. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT)
open CritFPTAS.KLA (aggQ valQ)
open scoped Matrix

namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.Eval

abbrev Args := Obj × List Mat × Vec × ℕ
abbrev encArgs := encProd encObj (encProd (encList encM) (encProd encV encUnary))
abbrev Stage := ℕ × Mat
abbrev encStage := encProd encUnary encM

variable {d r w n : ℕ}

structure Job (d : ℕ) where
  n : ℕ
  w : ℕ
  o : ObjRepT (Fin n) d
  A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ
  u : Fin w → ℚ
  t : ℕ

def mats {m : ℕ} (A : Fin m → Matrix (Fin w) (Fin w) ℚ) : List Mat :=
  List.ofFn fun i => LA.mat (A i)

def args (x : Job d) : Args := (obj x.o,mats x.A,LA.vec x.u,x.t)

def stage (x : Job d) (j : ℕ) : Stage :=
  (j,LA.mat (m := x.o.r) (n := x.w) (aggQ x.o x.A x.u j))

def init (a : Args) : Stage := (0,LA.outer a.1.2.2.1 a.2.2.1)

/-- For each aggregate row q, compute the k-th coordinate of A times that row. -/
def through (A X : Mat) (k : ℕ) : Vec :=
  LA.tab X.length fun q => LA.dot (LA.row A k) (LA.row X q)

def contribution (a : Args) (s : Stage) (p k i : ℕ) : ℚ :=
  LA.dot (LA.row (ObjMerge.coreAt a.1 s.1 i) p)
    (through (a.2.1.getD i []) s.2 k)

def advance (a : Args) (s : Stage) : Stage :=
  (s.1+1, LA.tabMat a.1.1 a.2.2.1.length fun p k =>
    LA.sumQ a.1.2.1.length (contribution a s p k))

def finish (e : Vec) (X : Mat) (v : Vec) : ℚ :=
  LA.dot v (LA.tab v.length fun k => LA.dot e (LA.col X k))

theorem init_eq (x : Job d) : init (args x) = stage x 0 := by
  change (0,LA.outer (LA.vec x.o.f) (LA.vec x.u)) = _
  rw [LA.outer_eq] <;> rfl

theorem through_eq (A : Matrix (Fin w) (Fin w) ℚ)
    (X : Matrix (Fin r) (Fin w) ℚ) (k : Fin w) :
    through (LA.mat A) (LA.mat X) k.val = LA.vec (fun q => (A *ᵥ X q) k) := by
  simp only [through,LA.length_mat,LA.tab_eq,LA.row_eq,LA.dot_eq,
    Matrix.mulVec,dotProduct] <;> rfl

theorem matrix_at {m : ℕ} (A : Fin m → Matrix (Fin w) (Fin w) ℚ) (i : Fin m) :
    (mats A).getD i.val [] = LA.mat (A i) := by
  rw [mats,List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_ofFn] <;> rfl

theorem contribution_eq (x : Job d) (j : ℕ) (p : Fin x.o.r) (k : Fin x.w)
    (i : Fin x.o.ent.length) :
    contribution (args x) (stage x j) p.val k.val i.val =
      ∑ q, CritFPTAS.KLA.coreQ x.o j i p q * (x.A i *ᵥ aggQ x.o x.A x.u j q) k := by
  have he : ObjMerge.coreAt (obj x.o) j i.val =
      LA.mat (CritFPTAS.KLA.coreQ x.o j i) := ObjMerge.coreAt_eq x.o j i
  simp only [contribution,args,stage,he,LA.row_eq,matrix_at]
  rw [through_eq (r := x.o.r) (x.A i) (aggQ x.o x.A x.u j) k,LA.dot_eq]

theorem advance_eq (x : Job d) (j : ℕ) :
    advance (args x) (stage x j) = stage x (j+1) := by
  have ht : (obj x.o).2.1.length = x.o.ent.length := by simp [obj]
  have hr : (obj x.o).1 = x.o.r := rfl
  change (j+1, LA.tabMat (obj x.o).1 (LA.vec x.u).length
    (fun p k => LA.sumQ (obj x.o).2.1.length (contribution (args x) (stage x j) p k))) = _
  rw [hr,ht,LA.length_vec,LA.tabMat_eq]
  refine Prod.ext rfl ?_
  change LA.mat (m := x.o.r) (n := x.w)
    (fun p k => LA.sumQ x.o.ent.length (contribution (args x) (stage x j) p.val k.val)) =
    LA.mat (m := x.o.r) (n := x.w) (aggQ x.o x.A x.u (j+1))
  apply congrArg (LA.mat (m := x.o.r) (n := x.w))
  funext p k
  simp only [LA.sumQ_eq,contribution_eq,aggQ]

theorem finish_eq (x : Job d) (v : Fin x.w → ℚ) :
    finish (LA.vec x.o.e) (stage x x.t).2 (LA.vec v) = valQ x.o x.t x.A x.u v := by
  simp only [stage,finish,LA.length_vec,LA.tab_eq,LA.dot_eq,valQ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LA.col_eq (m := x.o.r) (n := x.w) (aggQ x.o x.A x.u x.t) k,LA.dot_eq]

section Poly
variable {E : Type} {e : E ↪ List Bool} {a : E → Args} {s : E → Stage}
  {A X : E → Mat} {p k i : E → ℕ} {u v : E → Vec}

theorem init_poly : ComputableInPolyTime init encArgs encStage := by
  have ha : ComputableInPolyTime (fun a : Args => a) encArgs encArgs := id'
  exact (const 0).prod (LA.outer_poly ha.fst'.snd'.snd'.fst' ha.snd'.snd'.fst')

theorem through_poly (ha : ComputableInPolyTime A e encM) (hx : ComputableInPolyTime X e encM)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun z => through (A z) (X z) (k z)) e encV := by
  have hz := ComputableInPolyTime.fst e encUnary
  have hq := ComputableInPolyTime.snd e encUnary
  exact LA.tab_poly (f := fun z q => LA.dot (LA.row (A z) (k z)) (LA.row (X z) q))
    (length_list' hx) (LA.dot_poly ((LA.row_poly ha hk).comp hz) (LA.row_poly (hx.comp hz) hq))

theorem contribution_poly (ha : ComputableInPolyTime a e encArgs)
    (hs : ComputableInPolyTime s e encStage) (hp : ComputableInPolyTime p e encUnary)
    (hk : ComputableInPolyTime k e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun z => contribution (a z) (s z) (p z) (k z) (i z)) e encRat :=
  LA.dot_poly (LA.row_poly (ObjMerge.coreAt_poly ha.fst' hs.fst' hi) hp)
    (through_poly (listGetDWithInput ha.snd'.fst' hi []) hs.snd' hk)

theorem cell_poly (ha : ComputableInPolyTime a e encArgs)
    (hs : ComputableInPolyTime s e encStage) (hp : ComputableInPolyTime p e encUnary)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun z => LA.sumQ (a z).1.2.1.length
      (contribution (a z) (s z) (p z) (k z))) e encRat := by
  have hz := ComputableInPolyTime.fst e encUnary
  exact LA.sumQ_poly (f := fun z => contribution (a z) (s z) (p z) (k z))
    (length_list' ha.fst'.snd'.fst')
    (contribution_poly (ha.comp hz) (hs.comp hz) (hp.comp hz) (hk.comp hz)
      (ComputableInPolyTime.snd e encUnary))

theorem advance_poly : ComputableInPolyTime (fun z : Args × Stage => advance z.1 z.2)
    (encProd encArgs encStage) encStage := by
  have ha := ComputableInPolyTime.fst encArgs encStage
  have hs := ComputableInPolyTime.snd encArgs encStage
  have hz := ComputableInPolyTime.fst (encProd (encProd encArgs encStage) encUnary) encUnary
  exact (unary_add' hs.fst' (const 1)).prod (LA.tabMat_poly
    (f := fun (z : Args × Stage) p k => LA.sumQ z.1.1.2.1.length (contribution z.1 z.2 p k))
    ha.fst'.fst' (length_list' ha.snd'.snd'.fst')
    (cell_poly hz.fst'.fst' hz.fst'.snd' hz.snd' (ComputableInPolyTime.snd _ _)))

theorem finish_poly (hu : ComputableInPolyTime u e encV)
    (hx : ComputableInPolyTime X e encM) (hv : ComputableInPolyTime v e encV) :
    ComputableInPolyTime (fun z => finish (u z) (X z) (v z)) e encRat := by
  have hz := ComputableInPolyTime.fst e encUnary
  have hk := ComputableInPolyTime.snd e encUnary
  exact LA.dot_poly hv (LA.tab_poly (f := fun z k => LA.dot (u z) (LA.col (X z) k))
    (length_list' hv) (LA.dot_poly (hu.comp hz) (LA.col_poly (hx.comp hz) hk)))

end Poly

#print axioms advance_eq
#print axioms finish_eq
#print axioms advance_poly
end FPTASBoth.HardInput.Store.CompAlg.MixRow.Eval
