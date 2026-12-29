import FPTASBoth.Comp.BasisPoly
import FPTASBoth.Comp.Mix
import FPTASBoth.Comp.MixParams

/-! Reconstruct the output of compression from its computed cuts and effective keys. -/
open CritFPTAS CritFPTAS.CompC CritFPTAS.KEnum
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
namespace FPTASBoth.HardInput.Store.CompAlg.Output
variable {n d : ℕ}

def emptyEntry (k : Keys.Key) (w : ℕ) : Entry :=
  (k,LA.zeroMat w w,LA.ident w,List.replicate w 1)

def finalize (c : Columns) (t : ℕ) (η : ℚ) (u v : Vec) (k : Keys.Key) (a : Mat) : Entry :=
  if k.1 < t then LP.checkedEntry k (rounded c t η u v k.1 a)
  else emptyEntry k (dims c t).sum

def contribution (m : Mix) (c : Columns) (t : ℕ) (η : ℚ) (k : Keys.Key) : Entry :=
  let uv := vecs m (tauMix η m.length)
  finalize c t η uv.1 uv.2 k (CompAlg.core m k)

def result (m : Mix) (c : Columns) (t : ℕ) (η : ℚ) (ks : List Keys.Key) : Comp :=
  ((dims c t).sum,ks.map (contribution m c t η),start c t 0,start c t t)

def emitEntry (f : RProd (Fin n) d) (cs : List (CutQ f.r)) (t : ℕ)
    (η : ℚ) (k : TKey (Fin n) d) : CEntry (Fin n) d (widthD cs t) :=
  let p := outEnt f cs t η k
  ⟨k,p.1,p.2.1,p.2.2⟩

theorem finalize_eq (f : RProd (Fin n) d) (cs : List (CutQ f.r)) (t : ℕ)
    (η : ℚ) (k : TKey (Fin n) d) :
    finalize (kept cs) t η (LA.vec f.u) (LA.vec f.v) (Keys.packKey k) (LA.mat (f.A k)) =
      entry (emitEntry f cs t η k) := by
  have hk : (Keys.packKey k).1 = k.1 := rfl
  by_cases h : k.1 < t
  · rw [finalize,hk,if_pos h,rounded_eq,LP.checkedEntry_eq]
    simp only [emitEntry,outEnt,if_pos h,matA_eq,LOPerc.certEnt]
    cases KLA.contrCertOfLDL (roundG f cs t η k) with
    | none => rfl
    | some p => cases p; rfl
  · rw [finalize,hk,if_neg h,total_eq]
    simp only [emptyEntry,emitEntry,outEnt,if_neg h,entry,LA.zeroMat_eq,LA.ident_eq,
      List.ofFn_const]
    rfl

theorem contribution_eq (m : MixRepT (Fin n) d) (cs : List (CutQ (∑ i, (m.comp i).r)))
    (t : ℕ) (η : ℚ) (k : TKey (Fin n) d) :
    contribution (mix m) (kept cs) t η (Keys.packKey k) =
      entry (emitEntry (mixQ m (tauMix η m.len)) cs t η k) := by
  have hlen : (mix m).length = m.len := List.length_ofFn
  rw [contribution,hlen,vecs_eq,CompAlg.core_eq m (tauMix η m.len)]
  exact finalize_eq (mixQ m (tauMix η m.len)) cs t η k

theorem result_eq (P : DirectedProblem (Fin n) d) {T : PublicTable (Fin n) d}
    (sE : SuppEnum T) (m : MixRepT (Fin n) d) (cs : List (CutQ (∑ i, (m.comp i).r)))
    (t : ℕ) (η : ℚ) :
    result (mix m) (kept cs) t η ((outKeys P sE t).map Keys.packKey) =
      comp (outRep P sE (mixQ m (tauMix η m.len)) cs t η) := by
  rw [result,total_eq,start_eq cs t 0 (by omega) (by simp [blkDim]),
    start_eq cs t t (by omega) (by simp [blkDim])]
  simp only [List.map_map,Function.comp_def,contribution_eq,comp,outRep,LOT.repOfKeys,keyObj]
  rfl

section Poly
variable {X : Type} {e : X ↪ List Bool} {m : X → Mix} {c : X → Columns}
    {t : X → ℕ} {η : X → ℚ} {k : X → Keys.Key} {ks : X → List Keys.Key}

theorem contribution_poly (hm : ComputableInPolyTime m e encMix)
    (hc : ComputableInPolyTime c e encColumns) (ht : ComputableInPolyTime t e encUnary)
    (he : ComputableInPolyTime η e encRat) (hk : ComputableInPolyTime k e Keys.encKey) :
    ComputableInPolyTime (fun z => contribution (m z) (c z) (t z) (η z) (k z)) e encEntry := by
  have hv := vecs_poly hm (tauMix_poly he (length_list' hm))
  have hw := Index.total_poly (dims_poly hc ht)
  have hones : ComputableInPolyTime (fun _ : X => (1 : ℚ)) e encRat := const 1
  exact ite_decide (unary_lt' hk.fst' ht)
    (LP.checkedEntry_poly hk (rounded_poly hc ht he hv.fst' hv.snd' hk.fst'
      (CompAlg.core_poly hm hk)))
    (hk.prod ((LA.zeroMat_poly hw hw).prod
      ((LA.ident_poly hw).prod (ComputableInPolyTime.replicate hw hones))))

theorem result_poly (hm : ComputableInPolyTime m e encMix)
    (hc : ComputableInPolyTime c e encColumns) (ht : ComputableInPolyTime t e encUnary)
    (he : ComputableInPolyTime η e encRat) (hk : ComputableInPolyTime ks e (encList Keys.encKey)) :
    ComputableInPolyTime (fun z => result (m z) (c z) (t z) (η z) (ks z)) e encComp := by
  have hz := ComputableInPolyTime.fst e Keys.encKey
  have hmap := mapWithInput (f := fun z => contribution (m z) (c z) (t z) (η z)) hk
    (contribution_poly (hm.comp hz) (hc.comp hz) (ht.comp hz) (he.comp hz)
      (ComputableInPolyTime.snd e Keys.encKey))
  exact (Index.total_poly (dims_poly hc ht)).prod
    (hmap.prod ((start_poly hc ht (const 0)).prod (start_poly hc ht ht)))

end Poly
#print axioms result_eq
#print axioms result_poly
end FPTASBoth.HardInput.Store.CompAlg.Output
