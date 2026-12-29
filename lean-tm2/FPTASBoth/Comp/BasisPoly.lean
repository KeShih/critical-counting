import FPTASBoth.Comp.MixParams
import FPTASBoth.Comp.Basis

open CritFPTAS CritFPTAS.CompC
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
namespace FPTASBoth.HardInput.Store.CompAlg.Output
variable {X : Type} {e : X ↪ List Bool}
  {c : X → Columns} {u v : X → Vec} {a : X → Mat} {x y : X → Index.Coord}
  {t s j w : X → ℕ} {η : X → ℚ}

theorem block_poly (hc : ComputableInPolyTime c e encColumns)
    (hs : ComputableInPolyTime s e encUnary) :
    ComputableInPolyTime (fun z => block (c z) (s z)) e encM :=
  listGetDWithInput hc (unary_sub' hs (const 1)) []

theorem dim_poly (hc : ComputableInPolyTime c e encColumns)
    (ht : ComputableInPolyTime t e encUnary) (hs : ComputableInPolyTime s e encUnary) :
    ComputableInPolyTime (fun z => dim (c z) (t z) (s z)) e encUnary := by
  have h := ite_decide (hs.decide_eq' (const 0)) (const 1)
    (ite_decide (hs.decide_eq' ht) (const 1) (length_list' (block_poly hc hs)))
  exact h.of_enc_eq fun z => by
    apply congrArg Turing.MultiTapeTM.encUnary
    by_cases hz : s z = 0 <;> simp [dim,hz]

theorem dims_poly (hc : ComputableInPolyTime c e encColumns)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun z => dims (c z) (t z)) e Index.encWidths := by
  have hz := ComputableInPolyTime.fst e encUnary
  exact listTabulate (g := fun z => dim (c z) (t z)) (unary_add' ht (const 1))
    (dim_poly (hc.comp hz) (ht.comp hz) (ComputableInPolyTime.snd e encUnary))

theorem start_poly (hc : ComputableInPolyTime c e encColumns)
    (ht : ComputableInPolyTime t e encUnary) (hs : ComputableInPolyTime s e encUnary) :
    ComputableInPolyTime (fun z => start (c z) (t z) (s z)) e encV :=
  LA.unitVec_poly (Index.total_poly (dims_poly hc ht)) (Index.offset_poly (dims_poly hc ht) hs)

theorem basis_poly (hc : ComputableInPolyTime c e encColumns)
    (ht : ComputableInPolyTime t e encUnary) (he : ComputableInPolyTime η e encRat)
    (hu : ComputableInPolyTime u e encV) (hv : ComputableInPolyTime v e encV)
    (hx : ComputableInPolyTime x e Index.encCoord) :
    ComputableInPolyTime (fun z => basis (c z) (t z) (η z) (u z) (v z) (x z)) e encV := by
  have hs := block_poly hc hx.fst'
  have hb := LA.row_poly hs hx.snd'
  have hq := Arithmetic.lower (rat_div' (const 1) (LA.dot_poly hb hb))
    (tolB_poly ht he (length_list' hs) (length_list' hu))
  exact ite_decide (hx.fst'.decide_eq' (const 0)) hu
    (ite_decide (hx.fst'.decide_eq' ht) hv (LA.scaleVec_poly hq hb))

theorem cell_poly (hc : ComputableInPolyTime c e encColumns)
    (ht : ComputableInPolyTime t e encUnary) (he : ComputableInPolyTime η e encRat)
    (hu : ComputableInPolyTime u e encV) (hv : ComputableInPolyTime v e encV)
    (hj : ComputableInPolyTime j e encUnary) (ha : ComputableInPolyTime a e encM)
    (hx : ComputableInPolyTime x e Index.encCoord) (hy : ComputableInPolyTime y e Index.encCoord) :
    ComputableInPolyTime (fun z => cell (c z) (t z) (η z) (u z) (v z) (j z) (a z) (x z) (y z))
      e encRat := by
  have hb := basis_poly hc ht he hu hv hx
  have hd := basis_poly hc ht he hu hv hy
  have hw := length_list' hu
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hk := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hval := rat_mul' (rat_mul' (LA.readV_poly (hb.comp hz.fst') hz.snd')
    (LA.readM_poly (ha.comp hz.fst') hz.snd' hk)) (LA.readV_poly (hd.comp hz.fst') hk)
  have hinner := LA.sumQ_poly
    (f := fun p : X × ℕ => fun k => LA.readV (basis (c p.1) (t p.1) (η p.1)
      (u p.1) (v p.1) (x p.1)) p.2 * LA.readM (a p.1) p.2 k *
      LA.readV (basis (c p.1) (t p.1) (η p.1) (u p.1) (v p.1) (y p.1)) k)
    (hw.comp (ComputableInPolyTime.fst e encUnary)) hval
  exact ite_decide (ComputableInPolyTime.decide_and (hy.fst'.decide_eq' hj)
    (hx.fst'.decide_eq' (unary_add' hj (const 1))))
    (LA.sumQ_poly (f := fun z i => LA.sumQ (u z).length fun k =>
      LA.readV (basis (c z) (t z) (η z) (u z) (v z) (x z)) i * LA.readM (a z) i k *
      LA.readV (basis (c z) (t z) (η z) (u z) (v z) (y z)) k) hw hinner)
    (const 0)

theorem rounded_poly (hc : ComputableInPolyTime c e encColumns)
    (ht : ComputableInPolyTime t e encUnary) (he : ComputableInPolyTime η e encRat)
    (hu : ComputableInPolyTime u e encV) (hv : ComputableInPolyTime v e encV)
    (hj : ComputableInPolyTime j e encUnary) (ha : ComputableInPolyTime a e encM) :
    ComputableInPolyTime (fun z => rounded (c z) (t z) (η z) (u z) (v z) (j z) (a z))
      e encM := by
  have hw := dims_poly hc ht
  have hh := Index.total_poly hw
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hl := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  exact LA.shrinkRound_poly (kap0_poly ht he) (nOut_poly ht he hh)
    (LA.tabMat_poly (f := fun z k l => cell (c z) (t z) (η z) (u z) (v z) (j z) (a z)
      (Index.sigmaUnrank (dims (c z) (t z)) k) (Index.sigmaUnrank (dims (c z) (t z)) l)) hh hh
        (cell_poly (hc.comp hz.fst') (ht.comp hz.fst') (he.comp hz.fst') (hu.comp hz.fst')
          (hv.comp hz.fst') (hj.comp hz.fst') (ha.comp hz.fst')
          (Index.sigmaUnrank_poly (hw.comp hz.fst') hz.snd')
          (Index.sigmaUnrank_poly (hw.comp hz.fst') hl)))

#print axioms rounded_poly
end FPTASBoth.HardInput.Store.CompAlg.Output
