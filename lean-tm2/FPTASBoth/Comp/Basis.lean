import FPTASBoth.LP.Row
import FPTASBoth.Index
import CritFPTAS.CompCSem

/-! Compression bases in column order. At height zero the first column
has priority. Interior cuts may have no columns. -/
open CritFPTAS CritFPTAS.CompC
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
namespace FPTASBoth.HardInput.Store.CompAlg.Output

abbrev Columns := List Mat
abbrev encColumns : Columns ↪ List Bool := encList encM
variable {n d r : ℕ}

def kept (cs : List (CutQ r)) : Columns := cs.map fun c => c.bs.map LA.vec
def block (cs : Columns) (s : ℕ) : Mat := cs.getD (s-1) []
def dim (cs : Columns) (t s : ℕ) : ℕ :=
  if s = 0 ∨ s = t then 1 else (block cs s).length
def dims (cs : Columns) (t : ℕ) : List ℕ := (List.range (t+1)).map (dim cs t)

def basis (cs : Columns) (t : ℕ) (η : ℚ) (u v : Vec) (p : Index.Coord) : Vec :=
  if p.1 = 0 then u else if p.1 = t then v else
    let bs := block cs p.1
    let b := LA.row bs p.2
    LA.scaleVec (KLA.sqrtLo (1 / LA.dot b b) (tolB t η bs.length u.length)) b

def start (cs : Columns) (t s : ℕ) : Vec :=
  let w := dims cs t
  LA.unitVec w.sum (Index.offset w s)

theorem block_eq (cs : List (CutQ r)) (s : ℕ) :
    block (kept cs) s = (cs.getD (s - 1) (CutQ.none r)).bs.map LA.vec := by
  simp only [block,kept,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases cs[s-1]? <;> rfl

theorem dim_eq (cs : List (CutQ r)) (t : ℕ) (s : Fin (t+1)) :
    dim (kept cs) t s.val = blkDim cs t s := by
  simp only [dim,blkDim,block_eq,List.length_map]

theorem dims_eq (cs : List (CutQ r)) (t : ℕ) :
    dims (kept cs) t = List.ofFn (blkDim cs t) := by
  rw [dims,LA.range_eq]
  simp only [dim_eq]

theorem total_eq (cs : List (CutQ r)) (t : ℕ) :
    (dims (kept cs) t).sum = widthD cs t := by
  rw [dims_eq,Fin.sum_ofFn,widthD]

theorem row_eq (bs : List (Fin r → ℚ)) {i : ℕ} (h : i < bs.length) :
    LA.row (bs.map LA.vec) i = LA.vec (bs.getD i 0) := by
  simp [LA.row,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h]

theorem basis_eq (f : RProd (Fin n) d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ)
    (p : BIdx cs t) :
    basis (kept cs) t η (LA.vec f.u) (LA.vec f.v) (p.1.val,p.2.val) =
      LA.vec (fun a => blkB f cs t η p.1 a p.2) := by
  by_cases h : p.1.val = 0
  · simp [basis,blkB,h]
  by_cases g : p.1.val = t
  · have ht : t ≠ 0 := fun e => h (g.trans e)
    simp [basis,blkB,h,g,ht]
  have hi : p.2.val < (cs.getD (p.1.val - 1) (CutQ.none f.r)).bs.length := by
    simpa [blkDim,h,g] using p.2.isLt
  simp only [basis,if_neg h,if_neg g,block_eq,List.length_map,row_eq _ hi,LA.length_vec,
    LA.dot_eq,LA.scaleVec_eq,blkB]
  rfl

theorem start_eq (cs : List (CutQ r)) (t s : ℕ) (hs : s < t+1)
    (hp : 0 < blkDim cs t ⟨s,hs⟩) :
    start (kept cs) t s = LA.vec (blkUnit cs t s) := by
  let p : BIdx cs t := ⟨⟨s,hs⟩,⟨0,hp⟩⟩
  have hr : Index.offset (List.ofFn (blkDim cs t)) s = (finSigmaFinEquiv p).val := by
    simpa only [Index.sigmaRank,p,Nat.add_zero] using Index.sigmaRank_eq p
  simp only [start,dims_eq,Fin.sum_ofFn,hr,LA.unitVec,LA.tab_eq,blkUnit,
    dif_pos hs,dif_pos hp,decide_eq_true_eq]
  rfl

def cell (cs : Columns) (t : ℕ) (η : ℚ) (u v : Vec) (j : ℕ) (A : Mat)
    (x y : Index.Coord) : ℚ :=
  if y.1 = j ∧ x.1 = j+1 then
    let a := basis cs t η u v x
    let b := basis cs t η u v y
    LA.sumQ u.length fun i => LA.sumQ u.length fun k =>
      LA.readV a i * LA.readM A i k * LA.readV b k
  else 0

def core (cs : Columns) (t : ℕ) (η : ℚ) (u v : Vec) (j : ℕ) (A : Mat) : Mat :=
  let w := dims cs t
  LA.tabMat w.sum w.sum fun k l =>
    cell cs t η u v j A (Index.sigmaUnrank w k) (Index.sigmaUnrank w l)

def rounded (cs : Columns) (t : ℕ) (η : ℚ) (u v : Vec) (j : ℕ) (A : Mat) : Mat :=
  LA.shrinkRound (kap0 t η) (nOut t η (dims cs t).sum) (core cs t η u v j A)

variable (f : RProd (Fin n) d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ) (k : TKey (Fin n) d)

theorem cell_eq (x y : BIdx cs t) :
    cell (kept cs) t η (LA.vec f.u) (LA.vec f.v) k.1 (LA.mat (f.A k))
      (x.1.val,x.2.val) (y.1.val,y.2.val) = coreG f cs t η k x y := by
  simp only [cell,basis_eq f cs t η x,basis_eq f cs t η y,LA.length_vec,
    LA.sumQ_eq,LA.readV_eq,LA.readM_eq,coreG]

theorem core_eq :
    core (kept cs) t η (LA.vec f.u) (LA.vec f.v) k.1 (LA.mat (f.A k)) =
      LA.mat (LOT.reM finSigmaFinEquiv (coreG f cs t η k)) := by
  simp only [core,dims_eq,Fin.sum_ofFn,LA.tabMat_eq]
  apply congrArg (LA.mat (m := widthD cs t) (n := widthD cs t))
  funext i j
  rw [Index.sigmaUnrank_eq,Index.sigmaUnrank_eq]
  exact cell_eq f cs t η k (finSigmaFinEquiv.symm i) (finSigmaFinEquiv.symm j)

theorem rounded_eq :
    rounded (kept cs) t η (LA.vec f.u) (LA.vec f.v) k.1 (LA.mat (f.A k)) =
      LA.mat (roundG f cs t η k) := by
  rw [rounded,total_eq,core_eq,LA.shrinkRound_eq]
  rfl

#print axioms rounded_eq
end FPTASBoth.HardInput.Store.CompAlg.Output
