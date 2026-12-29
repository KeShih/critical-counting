import FPTASBoth.CIT.Grams
import FPTASBoth.LA.InverseCit

/-! Symmetrize by consulting the upper triangle, then add the diagonal
correction using each centre's actual mass. No positive-definiteness
hypothesis is needed because whitening preserves the fallback branch. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN

noncomputable section
namespace FPTASBoth.HardInput.CIT.Grams
variable {d n : ℕ}

def read (l : List Center) (i : ℕ) : Center := l.getD i (none,[],[],0)

theorem read_eq (cs : List (HRec (Fin n) d)) (i : Fin cs.length) :
    read (cs.map center) i.val = center (cs.get i) := by
  simp [read,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem i.isLt]

def table (d : ℕ) (p : Problem.Raw) (θ B : ℚ) (J s MA : ℕ) (l : List Center) : LA.Mat :=
  LA.tabMat l.length l.length fun i k =>
    if i ≤ k then gramEntry d p θ B J s MA (read l i) (read l k)
    else gramEntry d p θ B J s MA (read l k) (read l i)

theorem table_eq (hd : 1 ≤ d) (P : DirectedProblem (Fin n) d) (θ B : ℚ)
    (J s MA : ℕ) (hm : 0 < MA) (cs : List (HRec (Fin n) d)) :
    table d (Problem.pack P) θ B J s MA (cs.map center) =
      LA.mat (arrMat cs.length (gArr P θ B J s MA cs)) := by
  rw [table,List.length_map,LA.tabMat_eq]
  apply congrArg (LA.mat (m := cs.length) (n := cs.length))
  funext i k
  simp only [read_eq,gramEntry_eq hd P θ B J s MA hm]
  simp [arrMat,gArr,aget,mkArr] <;> rfl

def regularize (l : List Center) (δ : ℚ) (G : LA.Mat) : LA.Mat :=
  LA.tabMat l.length l.length fun i k =>
    LA.readM G i k + if i = k then δ ^ 2 / (read l i).2.2.2 else 0

theorem regularize_eq (cs : List (HRec (Fin n) d)) (δ : ℚ) (G : Array (Array ℚ)) :
    regularize (cs.map center) δ (LA.mat (arrMat cs.length G)) =
      LA.mat (arrMat cs.length (mkArr fun (i k : Fin cs.length) =>
        aget G i.val k.val + if i = k then δ ^ 2 / (cs.get i).m else 0)) := by
  rw [regularize,List.length_map,LA.tabMat_eq]
  apply congrArg (LA.mat (m := cs.length) (n := cs.length))
  funext i k
  simp only [LA.readM_eq,read_eq,Fin.val_inj]
  simp [arrMat,aget,mkArr,center]

def weights (d : ℕ) (p : Problem.Raw) (θ B : ℚ) (J s MA : ℕ) (l : List Center)
    (δ ρ : ℚ) : LA.Mat :=
  LA.whiten (regularize l δ (table d p θ B J s MA l)) ρ

theorem weights_eq (hd : 1 ≤ d) (P : DirectedProblem (Fin n) d) (q : Par) (s : ℕ) :
    let cs := centres P q.θ q.B q.J q.MA1 q.Mc s
    weights d (Problem.pack P) q.θ q.B q.J s (q.MA2 cs.length) (cs.map center) q.δ q.ρ =
      LA.mat (cutS P q s).W := by
  intro cs
  have hm : 0 < q.MA2 cs.length := Nat.succ_pos _
  rw [weights,table_eq hd P _ _ _ _ _ hm,regularize_eq,LA.whiten_eq] <;> rfl

section Poly
variable {X : Type} {e : X ↪ List Bool} {p : X → Problem.Raw} {θ B δ ρ : X → ℚ}
    {J s MA : X → ℕ} {l : X → List Center}

theorem read_poly {i : X → ℕ} (hl : ComputableInPolyTime l e (encList encCenter))
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => read (l x) (i x)) e encCenter :=
  listGetDWithInput hl hi (none,[],[],0)

theorem table_poly (d : ℕ) (hp : ComputableInPolyTime p e Problem.encRaw)
    (hθ : ComputableInPolyTime θ e encRat) (hB : ComputableInPolyTime B e encRat)
    (hJ : ComputableInPolyTime J e encUnary) (hs : ComputableInPolyTime s e encUnary)
    (hMA : ComputableInPolyTime MA e encUnary)
    (hl : ComputableInPolyTime l e (encList encCenter)) :
    ComputableInPolyTime (fun x => table d (p x) (θ x) (B x) (J x) (s x) (MA x) (l x))
      e LA.encMat := by
  have hxi := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hx := hxi.fst'
  have hi := hxi.snd'
  have hk := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have ha := read_poly (hl.comp hx) hi
  have hb := read_poly (hl.comp hx) hk
  exact LA.tabMat_poly (f := fun x i k =>
    if i ≤ k then gramEntry d (p x) (θ x) (B x) (J x) (s x) (MA x) (read (l x) i) (read (l x) k)
    else gramEntry d (p x) (θ x) (B x) (J x) (s x) (MA x) (read (l x) k) (read (l x) i))
    (length_list' hl) (length_list' hl)
    (ite_decide (unary_le' hi hk)
      (gramEntry_poly d (hp.comp hx) (hθ.comp hx) (hB.comp hx) (hJ.comp hx)
        (hs.comp hx) (hMA.comp hx) ha hb)
      (gramEntry_poly d (hp.comp hx) (hθ.comp hx) (hB.comp hx) (hJ.comp hx)
        (hs.comp hx) (hMA.comp hx) hb ha))

theorem regularize_poly {G : X → LA.Mat} (hl : ComputableInPolyTime l e (encList encCenter))
    (hδ : ComputableInPolyTime δ e encRat) (hG : ComputableInPolyTime G e LA.encMat) :
    ComputableInPolyTime (fun x => regularize (l x) (δ x) (G x)) e LA.encMat := by
  have hxi := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hx := hxi.fst'
  have hi := hxi.snd'
  have hk := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have ha := read_poly (hl.comp hx) hi
  exact LA.tabMat_poly (f := fun x i k =>
    LA.readM (G x) i k + if i = k then δ x ^ 2 / (read (l x) i).2.2.2 else 0)
    (length_list' hl) (length_list' hl)
    (rat_add' (LA.readM_poly (hG.comp hx) hi hk)
      (ite_decide (hi.decide_eq' hk)
        (rat_div' (rat_pow' (hδ.comp hx) (const 2)) ha.snd'.snd'.snd') (const 0)))

theorem weights_poly (d : ℕ) (hp : ComputableInPolyTime p e Problem.encRaw)
    (hθ : ComputableInPolyTime θ e encRat) (hB : ComputableInPolyTime B e encRat)
    (hJ : ComputableInPolyTime J e encUnary) (hs : ComputableInPolyTime s e encUnary)
    (hMA : ComputableInPolyTime MA e encUnary)
    (hl : ComputableInPolyTime l e (encList encCenter))
    (hδ : ComputableInPolyTime δ e encRat) (hρ : ComputableInPolyTime ρ e encRat) :
    ComputableInPolyTime (fun x => weights d (p x) (θ x) (B x) (J x) (s x) (MA x) (l x)
      (δ x) (ρ x)) e LA.encMat :=
  LA.whiten_poly (regularize_poly hl hδ (table_poly d hp hθ hB hJ hs hMA hl)) hρ
end Poly

#print axioms table_eq
#print axioms table_poly
#print axioms weights_eq
#print axioms weights_poly
end FPTASBoth.HardInput.CIT.Grams
end
