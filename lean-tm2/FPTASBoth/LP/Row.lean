import FPTASBoth.LP.SepRow
import FPTASBoth.LA.LDLCert

/-! Fixing the degree and accuracy constants selects one algorithm across all rows.
It receives the actual contact object after computing that row. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.MSA CritFPTAS.LOPerc
open CritFPTAS.LOT.ObjMerge (merge)
namespace FPTASBoth.HardInput.Store.LP

variable {d : ℕ}

abbrev encWork := encProd encRow encObj
def work (K : MSAConsts d) (b : Bool) (z : Row K) :=
  (rowInput K z,obj (contact K b z))

theorem row_certified (K : MSAConsts d) (hk : BoundsK MSATab.tabQ K) (b : Bool) :
    Realize encWork (work K b) encPoint
      (fun z => point (hfPt (merge (contact K b z)) z.2.val (rowPrm K b z))) :=
  Sep.row_point K hk b

/-- The fallback must change the matrix as well as both certificate entries. -/
def checkedEntry (key : Keys.Key) (A : Mat) : Entry :=
  let c := LA.LDL.certificate A
  let w := A.length
  let z := c.getD (LA.ident w,List.replicate w 1)
  (key,(if c.isSome then A else LA.zeroMat w w),z)

theorem checkedEntry_eq {n w : ℕ} (k : TKey (Fin n) d) (A : Matrix (Fin w) (Fin w) ℚ) :
    checkedEntry (Keys.packKey k) (LA.mat A) = entry (certEnt k A) := by
  simp only [checkedEntry,LA.LDL.certificate_eq,LA.length_mat,LA.LDL.packCert,certEnt]
  cases h : KLA.contrCertOfLDL A with
  | none =>
    simp only [Option.map_none,Option.isSome_none,Bool.false_eq_true,if_false,
      Option.getD_none,LA.zeroMat_eq,LA.ident_eq,entry,List.ofFn_const]
    rfl
  | some p => cases p; rfl

theorem checkedEntry_poly {X : Type} {e : X ↪ List Bool} {k : X → Keys.Key} {A : X → Mat}
    (hk : ComputableInPolyTime k e Keys.encKey) (hA : ComputableInPolyTime A e encM) :
    ComputableInPolyTime (fun x => checkedEntry (k x) (A x)) e encEntry := by
  have hw := length_list' hA
  have hc := LA.LDL.certificate_poly.comp hA
  have h₁ := ComputableInPolyTime.replicate hw
    (show ComputableInPolyTime (fun _ : X => (1 : ℚ)) e encRat from ComputableInPolyTime.const 1)
  exact hk.prod ((ComputableInPolyTime.ite (optionIsSome hc) hA (LA.zeroMat_poly hw hw)).prod
    (optionGetDWithInput hc ((LA.ident_poly hw).prod h₁)))

theorem one_product {n : ℕ} (x : CPRepT (Fin n) d) :
    [(1,comp x)] = mix (MixRepT.single 1 x) := by
  simp [mix,MixRepT.single]

#print axioms row_certified
#print axioms checkedEntry_eq
end FPTASBoth.HardInput.Store.LP
