import FPTASBoth.LA.Mirror
import FPTASBoth.LA.LDL
import CritFPTAS.CompCSem

/-! The raw SEL-HS state consists of the current projector and the kept
vectors in their order of selection. An unsuccessful step leaves this
entire state fixed. This permits a fixed-count loop, also on empty input. -/

open Turing.MultiTapeTM
open CritFPTAS
open scoped Matrix

namespace FPTASBoth.HardInput.Store.CompAlg

abbrev Cut := LA.Mat × List LA.Vec
abbrev encCut := encProd LA.encMat (encList LA.encVec)

variable {r : ℕ}

def cut (c : CompC.CutQ r) : Cut := (LA.mat c.Q, c.bs.map LA.vec)

namespace Sel

open FPTASBoth.LA

abbrev Par := Mat × ℚ × ℕ
abbrev encPar := encProd encMat (encProd encRat encNat)

def traceSq (A : Mat) : ℚ := sumQ A.length fun i => dot (row A i) (col A i)

def ray (A : Mat) (c : Vec) : ℚ := dot c (mulVec A c) / dot c c

/-- Zero columns are skipped. Equality of quotients retains the older index. -/
def improve (A : Mat) (a : Option ℕ) (i : ℕ) : Option ℕ :=
  let c := col A i
  if decide (dot c c = 0) then a
  else if a.isSome then
    if decide (ray A (col A (a.getD 0)) < ray A c) then some i else a
  else some i

def winner (A : Mat) : Option ℕ := (List.range A.length).foldl (improve A) none

def normInf (c : Vec) : ℚ := (c.map fun q => |q|).foldl max 0

def grid (N : ℕ) (x : Vec) : Vec :=
  tab x.length fun i => (⌊(N : ℚ) * readV x i⌋ : ℚ) / N

def proposed (A Q : Mat) (N i : ℕ) : Vec :=
  let c := col A i
  mulVec Q (grid N (scaleVec (normInf c)⁻¹ c))

def pick (C : Mat) (θ : ℚ) (N : ℕ) (Q : Mat) : Option Vec :=
  let A := mul Q.length (mul Q.length Q C) Q
  let j := winner A
  let b := proposed A Q N (j.getD 0)
  if decide (traceSq A ≤ θ) then none
  else if j.isSome then
    if decide (dot b b = 0) then none else some b
  else none

def advance (s : Cut) (o : Option Vec) : Cut :=
  let b := o.getD []
  if o.isSome then (projRankOne s.1 b, s.2 ++ [b]) else s

def step (p : Par) (s : Cut) : Cut := advance s (pick p.1 p.2.1 p.2.2 s.1)

def start (r : ℕ) : Cut := (ident r, [])

def reprPair (u : LDL.Square r × List (Fin r → ℚ)) : Cut := (mat u.1, u.2.map vec)

theorem traceSq_eq (A : LDL.Square r) : traceSq (mat A) = CompC.trSq A := by
  simp only [traceSq,length_mat,sumQ_eq,row_eq,col_eq,dot_eq,CompC.trSq]

theorem ray_eq (A : LDL.Square r) (c : Fin r → ℚ) :
    ray (mat A) (vec c) = CompC.rayQ A c := by
  rw [ray,mulVec_eq,dot_eq,dot_eq] <;> rfl

private def typedImprove (A : LDL.Square r) (a : Option (Fin r)) (k : Fin r) :
    Option (Fin r) :=
  if CompC.colOf A k ⬝ᵥ CompC.colOf A k = 0 then a else
    match a with
    | none => some k
    | some j => if CompC.rayQ A (CompC.colOf A j) < CompC.rayQ A (CompC.colOf A k)
      then some k else some j

private theorem improve_eq (A : LDL.Square r) (a : Option (Fin r)) (i : Fin r) :
    improve (mat A) (a.map Fin.val) i.val = (typedImprove A a i).map Fin.val := by
  have dist (p : Prop) [Decidable p] (a b : Option (Fin r)) :
      (if p then a else b).map Fin.val = if p then a.map Fin.val else b.map Fin.val := by
    by_cases h : p <;> simp [h]
  rw [typedImprove.eq_def, dist]
  cases a <;>
    simp only [improve,col_eq,dot_eq,ray_eq,CompC.colOf,dotProduct,
      Option.map_none,Option.map_some,Option.isSome_some,Option.isSome_none,
      Option.getD_some,decide_eq_true_eq,Bool.false_eq_true,↓reduceIte]
  all_goals first | rfl | (rw [dist] <;> rfl)

private theorem fold_eq (A : LDL.Square r) (l : List (Fin r)) (a : Option (Fin r)) :
    (l.map Fin.val).foldl (improve (mat A)) (a.map Fin.val) =
      (l.foldl (typedImprove A) a).map Fin.val := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,improve_eq]
    exact ih _

theorem winner_eq (A : LDL.Square r) : winner (mat A) = (CompC.bestCol A).map Fin.val := by
  have he : (List.finRange r).map Fin.val = List.range r := by
    apply List.ext_getElem
    · simp
    · intros
      simp
  rw [winner,length_mat,← he]
  exact fold_eq A (List.finRange r) none

theorem normInf_eq (c : Fin r → ℚ) : normInf (vec c) = CompC.supNorm c := by
  rw [normInf,vec,List.ofFn_eq_map,List.foldl_map,List.foldl_map] <;> rfl

theorem grid_eq (N : ℕ) (x : Fin r → ℚ) : grid N (vec x) = vec (CompC.gridRound N x) := by
  simp only [grid,length_vec,tab_eq,readV_eq]
  rfl

theorem proposed_eq (A Q : LDL.Square r) (N : ℕ) (k : Fin r) :
    proposed (mat A) (mat Q) N k.val =
      vec (Q *ᵥ CompC.gridRound N ((CompC.supNorm (CompC.colOf A k))⁻¹ • CompC.colOf A k)) := by
  simp only [proposed,col_eq,normInf_eq,scaleVec_eq,grid_eq,mulVec_eq]
  rfl

theorem pick_eq (C : LDL.Square r) (θ : ℚ) (N : ℕ) (Q : LDL.Square r) :
    pick (mat C) θ N (mat Q) = (CompC.selStep C θ N Q).map vec := by
  simp only [pick,length_mat,mul_eq,traceSq_eq,winner_eq,CompC.selStep,CompC.matA_eq,
    decide_eq_true_eq]
  by_cases ht : CompC.trSq (Q * C * Q) ≤ θ
  · simp [ht]
  simp only [if_neg ht]
  cases CompC.bestCol (Q * C * Q) with
  | none => rfl
  | some k =>
    simp only [Option.map_some,Option.getD_some,Option.isSome_some,↓reduceIte,
      proposed_eq,dot_eq,CompC.vecA_eq,dotProduct,decide_eq_true_eq] <;> split_ifs <;> rfl

theorem iterate_eq (C : LDL.Square r) (θ : ℚ) (N f : ℕ) (Q : LDL.Square r)
    (bs : List (Fin r → ℚ)) :
    (step (mat C,θ,N))^[f] (mat Q,bs.map vec) = reprPair (CompC.selHS C θ N f Q bs) := by
  induction f generalizing Q bs with
  | zero => rfl
  | succ f ih =>
    rw [Function.iterate_succ_apply,CompC.selHS]
    cases hb : CompC.selStep C θ N Q with
    | none =>
      have hs : step (mat C,θ,N) (mat Q,bs.map vec) = (mat Q,bs.map vec) := by
        simp only [step,pick_eq,hb] <;> rfl
      rw [hs,Function.iterate_fixed hs] <;> rfl
    | some b =>
      have hs : step (mat C,θ,N) (mat Q,bs.map vec) =
          (mat (KLA.projRankOne Q b),(bs ++ [b]).map vec) := by
        simp only [step,pick_eq,hb,advance,Option.map_some,Option.isSome_some,↓reduceIte,
          Option.getD_some,projRankOne_eq,List.map_append,List.map_cons,List.map_nil]
      simp only [hs,CompC.matA_eq,ih]

end Sel

/-- The grid denominator is binary. The caller supplies the iteration budget in unary.
For a ragged input, pad or truncate each row to the number of rows. -/
def select (C : LA.Mat) (θ : ℚ) (N f : ℕ) : Cut :=
  (Sel.step (LA.LDL.square C,θ,N))^[f] (Sel.start C.length)

theorem select_eq (C : Matrix (Fin r) (Fin r) ℚ) (θ : ℚ) (N f : ℕ) :
    select (LA.mat C) θ N f =
      cut ⟨(CompC.selHS C θ N f 1 []).1, (CompC.selHS C θ N f 1 []).2⟩ := by
  rw [select,LA.LDL.square_eq,LA.length_mat,Sel.start,LA.ident_eq]
  exact Sel.iterate_eq C θ N f 1 []

open CritFPTAS.CompC CritFPTAS.KEnum in
theorem Sel.cutStep_eq {d : ℕ} (cit : CITN.CITProc d) (kc : ℕ)
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (T : PublicTable V d) (sE : SuppEnum T) (X : ℕ) (f : RProd V d)
    (cs : List (CutQ f.r)) (s : ℕ) :
    select (LA.mat (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
      (covQ cit P T sE f cs s (etaC kc X f.r))))
      (theta kc X) (nSel kc X f.r) (fuel kc X) = cut (cutStep cit kc P T sE X f cs s) :=
  select_eq _ _ _ _

#print axioms Sel.winner_eq
#print axioms Sel.pick_eq
#print axioms Sel.iterate_eq
#print axioms select_eq
#print axioms Sel.cutStep_eq

end FPTASBoth.HardInput.Store.CompAlg
