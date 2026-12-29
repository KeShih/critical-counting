import FPTASBoth.CIT.Data

open Turing.MultiTapeTM CritFPTAS CritFPTAS.CITN
namespace FPTASBoth.HardInput.CIT
abbrev Center := Dart × List ℕ × Visits × ℚ
abbrev encCenter := encProd encDart (encProd (encList encUnary) (encProd encVisits encRat))
def center {n d : ℕ} (a : HRec (Fin n) d) : Center :=
  (dart a.u,a.E.map Fin.val,visits a.D,a.m)

abbrev Params := ℚ × ℕ × ℚ × ℚ × ℚ × ℚ × ℚ × ℕ × ℕ × ℚ
abbrev encParams := encProd encRat (encProd encUnary (encProd encRat (encProd encRat
  (encProd encRat (encProd encRat (encProd encRat (encProd encUnary (encProd encUnary encRat))))))))
def params (q : Par) : Params := (q.θ,q.J,q.B,q.δ,q.ρ,q.ζG,q.ζ,q.Mc,q.MA1,q.hh)
end FPTASBoth.HardInput.CIT
