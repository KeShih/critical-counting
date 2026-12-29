import FPTASBoth.IndexRealize
import FPTASBoth.HardLocalSchedule

/-! Tensor products of an unknown objective and a known component.
The right-hand coordinate varies fastest, exactly as in finProdFinEquiv.
The two widths are explicit, so an empty entry list does not lose its
dimension. The raw machines make no rectangularity assumption. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT TKey)
open CritFPTAS.I4 (JTerm kronQ kronObj)

namespace FPTASBoth.HardInput.Store.Kron
open ObjMerge (Core Item encItem read_matrix)
open Keys (Key encKey packKey)

def vprod (m n : ℕ) (u v : Vec) : Vec :=
  LA.tab (m*n) fun i =>
    LA.readV u (Index.prodUnrank n i).1 * LA.readV v (Index.prodUnrank n i).2

def mprod (m n : ℕ) (A B : Mat) : Mat :=
  LA.tabMat (m*n) (m*n) fun i j =>
    LA.readM A (Index.prodUnrank n i).1 (Index.prodUnrank n j).1 *
    LA.readM B (Index.prodUnrank n i).2 (Index.prodUnrank n j).2

/-- Split at the exact number of unknown trials. A short input leaves
an empty known suffix. Both keys keep the original letter. -/
def leftKey (k : ℕ) (a : Key) : Key := Local.restrictKey k a.2.2.2.1 a
def rightKey (k : ℕ) (a : Key) : Key :=
  (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.drop k)

def entry (k m n : ℕ) (A : Key → Mat) (p : Item) : Item :=
  (leftKey k p.1, mprod m n p.2 (A p.1))

def combine (k n : ℕ) (u v : Vec) (A : Key → Mat) (o : Obj) : Obj :=
  (o.1 * n, o.2.1.map (entry k o.1 n A),
    vprod o.1 n o.2.2.1 u, vprod o.1 n o.2.2.2 v)

section Correct
variable {m n d : ℕ}

theorem vprod_eq (u : Fin m → ℚ) (v : Fin n → ℚ) :
    vprod m n (LA.vec u) (LA.vec v) =
      LA.vec (fun i : Fin (m*n) =>
        u (finProdFinEquiv.symm i).1 * v (finProdFinEquiv.symm i).2) := by
  rw [vprod, LA.tab_eq]
  refine congrArg (LA.vec (n := m*n)) ?_
  funext i
  simp only [Index.prodUnrank_eq i, LA.readV_eq]

theorem mprod_eq (A : Core m) (B : Core n) :
    mprod m n (matrix A) (matrix B) = matrix (kronQ A B) := by
  rw [mprod, LA.tabMat_eq]
  refine congrArg (LA.mat (m := m*n) (n := m*n)) ?_
  funext i j
  simp only [Index.prodUnrank_eq i, Index.prodUnrank_eq j, read_matrix, kronQ]

theorem leftKey_eq (k : ℕ) (a : TKey (Fin n) d) :
    leftKey k (packKey a) =
      packKey (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.take k) := by
  simp only [leftKey, Local.restrictKey, packKey, List.map_take]

theorem rightKey_eq (k : ℕ) (a : TKey (Fin n) d) :
    rightKey k (packKey a) =
      packKey (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.drop k) := by
  simp only [rightKey, packKey, List.map_drop]

theorem combine_eq (τ : JTerm (Fin n) d) (A : Key → Mat)
    (ha : ∀ a : TKey (Fin n) d, A (packKey a) = matrix (τ.A a)) (o : ObjRepT (Fin n) d) :
    combine τ.kU τ.r (LA.vec τ.uK) (LA.vec τ.vK) A (obj o) = obj (kronObj τ o) := by
  have hf := vprod_eq o.f τ.uK
  have he := vprod_eq o.e τ.vK
  unfold LA.vec at hf he
  simp only [combine, obj, entry, List.map_map, Function.comp_def, ha, mprod_eq, hf, he,
    leftKey_eq, kronObj, CritFPTAS.I4.JTerm.projU, LA.vec]

end Correct

section Poly
variable {X : Type} {e : X ↪ List Bool} {m n k : X → ℕ} {u v : X → Vec}
  {A B : X → Mat} {q : X → Key} {o : X → Obj}

theorem vprod_poly (hm : ComputableInPolyTime m e encUnary)
    (hn : ComputableInPolyTime n e encUnary) (hu : ComputableInPolyTime u e encV)
    (hv : ComputableInPolyTime v e encV) :
    ComputableInPolyTime (fun x => vprod (m x) (n x) (u x) (v x)) e encV := by
  have hx := ComputableInPolyTime.fst e encUnary
  have hp := Index.prodUnrank_poly (hn.comp hx) (ComputableInPolyTime.snd e encUnary)
  exact LA.tab_poly (f := fun x i =>
      LA.readV (u x) (Index.prodUnrank (n x) i).1 * LA.readV (v x) (Index.prodUnrank (n x) i).2)
    (unary_mul' hm hn) (rat_mul' (LA.readV_poly (hu.comp hx) hp.fst')
      (LA.readV_poly (hv.comp hx) hp.snd'))

theorem mprod_poly (hm : ComputableInPolyTime m e encUnary)
    (hn : ComputableInPolyTime n e encUnary) (hA : ComputableInPolyTime A e encM)
    (hB : ComputableInPolyTime B e encM) :
    ComputableInPolyTime (fun x => mprod (m x) (n x) (A x) (B x)) e encM := by
  have hxi := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hi := Index.prodUnrank_poly (hn.comp hxi.fst') hxi.snd'
  have hj := Index.prodUnrank_poly (hn.comp hxi.fst')
    (ComputableInPolyTime.snd (encProd e encUnary) encUnary)
  have hmn := unary_mul' hm hn
  exact LA.tabMat_poly (f := fun x i j =>
      LA.readM (A x) (Index.prodUnrank (n x) i).1 (Index.prodUnrank (n x) j).1 *
      LA.readM (B x) (Index.prodUnrank (n x) i).2 (Index.prodUnrank (n x) j).2)
    hmn hmn (rat_mul' (LA.readM_poly (hA.comp hxi.fst') hi.fst' hj.fst')
      (LA.readM_poly (hB.comp hxi.fst') hi.snd' hj.snd'))

theorem leftKey_poly (hk : ComputableInPolyTime k e encUnary)
    (hq : ComputableInPolyTime q e encKey) :
    ComputableInPolyTime (fun x => leftKey (k x) (q x)) e encKey :=
  Local.restrictKeyPoly hk hq.snd'.snd'.snd'.fst' hq

theorem rightKey_poly (hk : ComputableInPolyTime k e encUnary)
    (hq : ComputableInPolyTime q e encKey) :
    ComputableInPolyTime (fun x => rightKey (k x) (q x)) e encKey :=
  hq.fst'.prod (hq.snd'.fst'.prod (hq.snd'.snd'.fst'.prod (hq.snd'.snd'.snd'.fst'.prod
    (listDropWithInput hq.snd'.snd'.snd'.snd' hk))))

theorem combine_poly {f : X → Key → Mat}
    (hk : ComputableInPolyTime k e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hu : ComputableInPolyTime u e encV) (hv : ComputableInPolyTime v e encV)
    (hf : ComputableInPolyTime (fun p : X × Key => f p.1 p.2) (encProd e encKey) encM)
    (ho : ComputableInPolyTime o e encObj) :
    ComputableInPolyTime (fun x => combine (k x) (n x) (u x) (v x) (f x) (o x)) e encObj := by
  have hx := ComputableInPolyTime.fst e encItem
  have hp := ComputableInPolyTime.snd e encItem
  have hb := hf.comp (hx.prod hp.fst')
  have he := (leftKey_poly (hk.comp hx) hp.fst').prod
    (mprod_poly (ho.fst'.comp hx) (hn.comp hx) hp.snd' hb)
  have hl := mapWithInput (f := fun x => entry (k x) (o x).1 (n x) (f x)) ho.snd'.fst' he
  exact (unary_mul' ho.fst' hn).prod (hl.prod
    ((vprod_poly ho.fst' hn ho.snd'.snd'.fst' hu).prod
      (vprod_poly ho.fst' hn ho.snd'.snd'.snd' hv)))

end Poly
#print axioms vprod_eq
#print axioms mprod_eq
#print axioms combine_poly
end FPTASBoth.HardInput.Store.Kron
