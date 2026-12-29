import FPTASBoth.HardMergeRead
import FPTASBoth.IndexRealize
import FPTASBoth.Arithmetic
import CritFPTAS.MSARunN_mixUVM_val

/-! The ordered direct sum used in MIX-Q. Only the requested key is
materialized. The two coordinates of either endpoint or of a core entry
are decoded from the same ordered list of widths, including empty blocks. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (MixRepT TKey)
open CritFPTAS.CompC (mixQ sgnQ)
open CritFPTAS.KLA (sqrtLo)
open CritFPTAS.MSARun (mixWM mixUVM fAM mixUVM_val_proof fAM_val_proof)
open CriticalCounting.Walks.Cost (foldlL_val)
namespace FPTASBoth.HardInput.Store.CompAlg

abbrev encEnds := encProd encV encV

def widths (m : Mix) : List ℕ := m.map fun p => p.2.1
def width (m : Mix) : ℕ := (widths m).sum
def locate (m : Mix) (a : ℕ) : Index.Coord := Index.sigmaUnrank (widths m) a
def term (m : Mix) (i : ℕ) : ℚ × Comp := m.getD i (0,0,[],[],[])

def endpoints (m : Mix) (τ : ℚ) (p : Index.Coord) : ℚ × ℚ :=
  let z := term m p.1
  let a := sqrtLo |z.1| τ
  (a * LA.readV z.2.2.2.1 p.2, sgnQ z.1 * a * LA.readV z.2.2.2.2 p.2)

def vecs (m : Mix) (τ : ℚ) : LA.Vec × LA.Vec :=
  (LA.tab (width m) fun a => (endpoints m τ (locate m a)).1,
   LA.tab (width m) fun a => (endpoints m τ (locate m a)).2)

def diagonal (m : Mix) (κ : Keys.Key) (p q : Index.Coord) : ℚ :=
  if p.1 = q.1 then LA.readM (ObjMerge.lookup (term m p.1).2 κ) p.2 q.2 else 0

def core (m : Mix) (κ : Keys.Key) : LA.Mat :=
  LA.tabMat (width m) (width m) fun a b => diagonal m κ (locate m a) (locate m b)

section Spec
variable {n d : ℕ} (m : MixRepT (Fin n) d)

theorem widths_eq : widths (mix m) = List.ofFn fun i => (m.comp i).r := by
  rw [widths,mix,map_array] <;> rfl

theorem width_eq : width (mix m) = ∑ i, (m.comp i).r := by
  rw [width,widths_eq,Fin.sum_ofFn]

theorem width_mixQ (τ : ℚ) : width (mix m) = (mixQ m τ).r := width_eq m

theorem term_eq (i : Fin m.len) :
    term (mix m) i.val = (m.coef i,comp (m.comp i)) := by
  rw [term,mix,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn] <;> rfl

abbrev component := Σ i : Fin m.len, Fin (m.comp i).r
abbrev position := Fin (∑ i, (m.comp i).r)
def unpack (p : component m) : Index.Coord := (p.1.val,p.2.val)
def indexOf (a : position m) : component m :=
  (finSigmaFinEquiv (n := fun i => (m.comp i).r)).symm a

theorem locate_eq (a : position m) :
    locate (mix m) a.val = unpack m (indexOf m a) := by
  rw [locate,widths_eq]
  exact Index.sigmaUnrank_eq (w := fun i => (m.comp i).r) a

theorem endpoints_eq (τ : ℚ) (p : component m) :
    endpoints (mix m) τ (unpack m p) =
      (sqrtLo |m.coef p.1| τ * (m.comp p.1).u p.2,
       sgnQ (m.coef p.1) * sqrtLo |m.coef p.1| τ * (m.comp p.1).v p.2) := by
  simp only [endpoints,unpack,term_eq]
  change (sqrtLo |m.coef p.1| τ * LA.readV (LA.vec (m.comp p.1).u) p.2.val,
    sgnQ (m.coef p.1) * sqrtLo |m.coef p.1| τ *
      LA.readV (LA.vec (m.comp p.1).v) p.2.val) = _
  rw [LA.readV_eq,LA.readV_eq]

theorem vecs_eq (τ : ℚ) :
    vecs (mix m) τ = (LA.vec (mixQ m τ).u,LA.vec (mixQ m τ).v) := by
  simp only [vecs,width_eq,LA.tab_eq,locate_eq,endpoints_eq] <;> rfl

theorem diagonal_eq (κ : TKey (Fin n) d) (p q : component m) :
    diagonal (mix m) (Keys.packKey κ) (unpack m p) (unpack m q) =
      Matrix.blockDiagonal' (fun i => (m.comp i).mat κ) p q := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  by_cases h : i = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq]
    change (if i.val = i.val then
      LA.readM (ObjMerge.lookup (term (mix m) i.val).2 (Keys.packKey κ)) a.val b.val
      else 0) = _
    rw [if_pos rfl,term_eq]
    exact (congrArg (fun A => LA.readM A a.val b.val)
      (ObjMerge.lookup_eq (m.comp i) κ)).trans (ObjMerge.read_matrix ((m.comp i).mat κ) a b)
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    simp only [diagonal,unpack,Fin.val_inj,if_neg h]

theorem core_eq (τ : ℚ) (κ : TKey (Fin n) d) :
    core (mix m) (Keys.packKey κ) = LA.mat ((mixQ m τ).A κ) := by
  simp only [core,width_eq,LA.tabMat_eq,locate_eq,diagonal_eq] <;> rfl

theorem mixWM_eq : width (mix m) = (mixWM m).val := by
  rw [width_eq,Fin.sum_univ_def,List.sum_eq_foldl,List.foldl_map]
  symm
  exact foldlL_val _ _ (fun _ _ => rfl) _ _

theorem mixUVM_eq (τ : ℚ) :
    vecs (mix m) τ = (LA.vec (mixUVM m τ).val.1,LA.vec (mixUVM m τ).val.2) := by
  rw [mixUVM_val_proof,vecs_eq]
  rfl

theorem fAM_eq (ce : ℕ) (κ : TKey (Fin n) d) :
    core (mix m) (Keys.packKey κ) = LA.mat (fAM ce m κ).val := by
  rw [fAM_val_proof ce m 0 κ,core_eq m 0]
  rfl

end Spec

section Poly
variable {X : Type} {e : X ↪ List Bool} {m : X → Mix} {p q : X → Index.Coord}
    {i : X → ℕ} {τ : X → ℚ} {κ : X → Keys.Key}

theorem widths_poly (hm : ComputableInPolyTime m e encMix) :
    ComputableInPolyTime (fun z => widths (m z)) e Index.encWidths :=
  (ComputableInPolyTime.map (ComputableInPolyTime.snd encRat encComp).fst').comp hm

theorem width_poly (hm : ComputableInPolyTime m e encMix) :
    ComputableInPolyTime (fun z => width (m z)) e encUnary :=
  Index.total_poly (widths_poly hm)

theorem locate_poly (hm : ComputableInPolyTime m e encMix)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun z => locate (m z) (i z)) e Index.encCoord :=
  Index.sigmaUnrank_poly (widths_poly hm) hi

theorem term_poly (hm : ComputableInPolyTime m e encMix)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun z => term (m z) (i z)) e (encProd encRat encComp) :=
  listGetDWithInput hm hi (0,0,[],[],[])

theorem endpoints_poly (hm : ComputableInPolyTime m e encMix)
    (hτ : ComputableInPolyTime τ e encRat) (hp : ComputableInPolyTime p e Index.encCoord) :
    ComputableInPolyTime (fun z => endpoints (m z) (τ z) (p z)) e (encProd encRat encRat) := by
  have ha : ComputableInPolyTime (fun z : ℚ => |z|) encRat encRat :=
    (rat_max.comp (ComputableInPolyTime.id'.prod rat_neg)).of_enc_eq
      fun z => congrArg encRat (abs_eq_max_neg (a := z))
  have hz := term_poly hm hp.fst'
  have hs : ComputableInPolyTime (fun z => sgnQ (term (m z) (p z).1).1) e encRat :=
    ite_decide (rat_le' (const 0) hz.fst') (const 1) (const (-1))
  have hw := Arithmetic.lower (ha.comp hz.fst') hτ
  have hu := LA.readV_poly hz.snd'.snd'.snd'.fst' hp.snd'
  have hv := LA.readV_poly hz.snd'.snd'.snd'.snd' hp.snd'
  exact (rat_mul' hw hu).prod (rat_mul' (rat_mul' hs hw) hv)

theorem vecs_poly (hm : ComputableInPolyTime m e encMix)
    (hτ : ComputableInPolyTime τ e encRat) :
    ComputableInPolyTime (fun z => vecs (m z) (τ z)) e encEnds := by
  have hz := ComputableInPolyTime.fst e encUnary
  have hi := ComputableInPolyTime.snd e encUnary
  have he := endpoints_poly (hm.comp hz) (hτ.comp hz) (locate_poly (hm.comp hz) hi)
  exact (LA.tab_poly (f := fun z i => (endpoints (m z) (τ z) (locate (m z) i)).1)
    (width_poly hm) he.fst').prod
    (LA.tab_poly (f := fun z i => (endpoints (m z) (τ z) (locate (m z) i)).2)
      (width_poly hm) he.snd')

theorem diagonal_poly (hm : ComputableInPolyTime m e encMix)
    (hk : ComputableInPolyTime κ e Keys.encKey)
    (hp : ComputableInPolyTime p e Index.encCoord) (hq : ComputableInPolyTime q e Index.encCoord) :
    ComputableInPolyTime (fun z => diagonal (m z) (κ z) (p z) (q z)) e encRat :=
  ite_decide (hp.fst'.decide_eq' hq.fst')
    (LA.readM_poly (ObjMerge.lookup_poly (term_poly hm hp.fst').snd' hk) hp.snd' hq.snd')
    (const 0)

theorem core_poly (hm : ComputableInPolyTime m e encMix)
    (hk : ComputableInPolyTime κ e Keys.encKey) :
    ComputableInPolyTime (fun z => core (m z) (κ z)) e encM := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hb := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have h := hm.comp hz.fst'
  exact LA.tabMat_poly (f := fun z a b =>
    diagonal (m z) (κ z) (locate (m z) a) (locate (m z) b)) (width_poly hm) (width_poly hm)
    (diagonal_poly h (hk.comp hz.fst') (locate_poly h hz.snd') (locate_poly h hb))

end Poly

theorem width_raw : ComputableInPolyTime width encMix encUnary :=
  width_poly (m := fun m => m) ComputableInPolyTime.id'

theorem vecs_raw : ComputableInPolyTime (fun p : Mix × ℚ => vecs p.1 p.2)
    (encProd encMix encRat) encEnds :=
  vecs_poly (ComputableInPolyTime.fst encMix encRat) (ComputableInPolyTime.snd encMix encRat)

theorem core_raw : ComputableInPolyTime (fun p : Mix × Keys.Key => core p.1 p.2)
    (encProd encMix Keys.encKey) encM :=
  core_poly (ComputableInPolyTime.fst encMix Keys.encKey)
    (ComputableInPolyTime.snd encMix Keys.encKey)

#print axioms width_eq
#print axioms vecs_eq
#print axioms core_eq
#print axioms mixWM_eq
#print axioms mixUVM_eq
#print axioms fAM_eq
#print axioms width_raw
#print axioms vecs_raw
#print axioms core_raw
end FPTASBoth.HardInput.Store.CompAlg
