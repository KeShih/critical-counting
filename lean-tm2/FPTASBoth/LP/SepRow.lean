import FPTASBoth.LP.SepSearch
import FPTASBoth.LP.ParamsRow

/-! The point used by either side of an actual linear oracle call. Its
parameters, objective, and height all come from the current row. -/

open Turing.MultiTapeTM
open CritFPTAS.LOPerc (hfPt)
open CritFPTAS.LOT.ObjMerge (merge)
open CritFPTAS.MSA (MSAConsts BoundsK)

namespace FPTASBoth.HardInput.Store.LP

theorem Sep.row_point {d : ℕ} (K : MSAConsts d)
    (hk : BoundsK CritFPTAS.MSATab.tabQ K) (b : Bool) :
    Realize (encProd encRow encObj) (fun z => (rowInput K z,obj (contact K b z)))
      encPoint (fun z => point (hfPt (merge (contact K b z)) z.2.val (rowPrm K b z))) := by
  have ho := ObjMerge.row_realize K b
  have hp := prm_realize K hk b
  have ht : Realize (encProd encRow encObj) (fun z => (rowInput K z,obj (contact K b z)))
      encUnary (fun z => z.2.val) :=
    ⟨_,(ComputableInPolyTime.fst encRow encObj).snd',fun _ => rfl⟩
  have hη (z : Row K) : 0 < rowEta K z :=
    K.c.etaLT_pos K.hd hk.2.1 (n := (visit K z).x.n) (visit K z).precision
  exact certified (n := fun z => (visit K z).x.n) (t := fun z => z.2.val)
    (o := fun z => merge (contact K b z)) (η := rowEta K)
    (hasSeparation d) ho ht (Sep.width_realize ho) hη
    (hp.post prm_ε_poly) (hp.post prm_ρ_poly) (hp.post prm_Ng_poly) (hp.post prm_K_poly)
    (hp.post prm_δb_poly) (hp.post prm_nb_poly) (hp.post prm_Hb_poly)

#print axioms Sep.row_point

end FPTASBoth.HardInput.Store.LP

