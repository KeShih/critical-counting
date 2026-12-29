import FPTASBoth.CIT.CenterPoolData
import FPTASBoth.CIT.CenterPoolExtend
import FPTASBoth.CIT.Grams

/-! One cut of centre herding. The horizon used in the Gram entry is
the remaining length after the extension, with natural subtraction. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN
namespace FPTASBoth.HardInput.CIT

noncomputable def centerStep (d : ℕ) (p : Problem.Raw) (θ B : ℚ) (J s MA Mc j : ℕ)
    (l : List Center) : List Center :=
  (centerGroups d p l).flatMap fun z =>
    centerPool (centerGram d p θ B J s MA (s - (j + 1)) z.1) Mc z.2

theorem centerStep_eq {d n : ℕ} (hd : 1 ≤ d) (P : DirectedProblem (Fin n) d)
    (θ B : ℚ) (J s MA Mc j : ℕ) (hm : 0 < MA) (l : List (HRec (Fin n) d)) :
    centerStep d (Problem.pack P) θ B J s MA Mc j (l.map center) =
      (hStep P θ B J s MA Mc j l).map center := by
  rw [centerStep,centerGroups_eq,hStep,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro z _
  exact centerPool_eq
    (g := centerGram d (Problem.pack P) θ B J s MA (s - (j + 1)) (dart z.1))
    (G := hGram P θ B J s MA (s - (j + 1)) z.1)
    (centerGram_eq hd P θ B J s MA (s - (j + 1)) hm z.1) Mc z.2

theorem centerStep_poly {X : Type} {e : X ↪ List Bool} {p : X → Problem.Raw}
    {θ B : X → ℚ} {J s MA Mc j : X → ℕ} {l : X → List Center} (d : ℕ)
    (hp : ComputableInPolyTime p e Problem.encRaw)
    (hθ : ComputableInPolyTime θ e encRat) (hB : ComputableInPolyTime B e encRat)
    (hJ : ComputableInPolyTime J e encUnary) (hs : ComputableInPolyTime s e encUnary)
    (hMA : ComputableInPolyTime MA e encUnary) (hMc : ComputableInPolyTime Mc e encUnary)
    (hj : ComputableInPolyTime j e encUnary)
    (hl : ComputableInPolyTime l e (encList encCenter)) :
    ComputableInPolyTime (fun x => centerStep d (p x) (θ x) (B x) (J x) (s x)
      (MA x) (Mc x) (j x) (l x)) e (encList encCenter) := by
  let v := encProd encDart (encList encCenter)
  let w := encProd encCenter encCenter
  have hx := ComputableInPolyTime.fst e v
  have hz := ComputableInPolyTime.snd e v
  have hq := ComputableInPolyTime.fst (encProd e v) w
  have hab := ComputableInPolyTime.snd (encProd e v) w
  have hy := hx.comp hq
  have hr := unary_sub' hs (unary_add' hj (const 1))
  have hg := centerGram_poly d (hp.comp hy) (hθ.comp hy) (hB.comp hy)
    (hJ.comp hy) (hs.comp hy) (hMA.comp hy) (hr.comp hy)
    (hz.fst'.comp hq) hab.fst' hab.snd'
  exact flatMapWithInput (f := fun x (z : Dart × List Center) =>
    centerPool (centerGram d (p x) (θ x) (B x) (J x) (s x) (MA x)
      (s x - (j x + 1)) z.1) (Mc x) z.2) (centerGroups_poly d hp hl)
    (centerPool_poly (g := fun t : X × Dart × List Center =>
      centerGram d (p t.1) (θ t.1) (B t.1) (J t.1) (s t.1) (MA t.1)
        (s t.1 - (j t.1 + 1)) t.2.1) hg (hMc.comp hx) hz.snd')

#print axioms centerStep_eq
#print axioms centerStep_poly
end FPTASBoth.HardInput.CIT
