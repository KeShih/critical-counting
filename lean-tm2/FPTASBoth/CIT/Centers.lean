import FPTASBoth.CIT.CenterSize
import FPTASBoth.CIT.CenterPool

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN
namespace FPTASBoth.HardInput.CIT
namespace Centers

abbrev Input := Problem.Raw × ℚ × ℚ × ℕ × ℕ × ℕ × ℕ
abbrev encInput := encProd Problem.encRaw (encProd encRat (encProd encRat
  (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))))
abbrev Tape := ℕ × List Center
abbrev encTape := encProd encUnary (encList encCenter)
structure Task (d : ℕ) where
  n : ℕ
  P : DirectedProblem (Fin n) d
  θ : ℚ
  B : ℚ
  J : ℕ
  s : ℕ
  MA : ℕ
  Mc : ℕ
  hd : 1 ≤ d
  hm : 0 < MA
  hc : 0 < Mc

variable {d : ℕ}

def input (x : Task d) : Input := (Problem.pack x.P,x.θ,x.B,x.J,x.s,x.MA,x.Mc)
def tape (x : Task d) (j : ℕ) : Tape :=
  (j,(centerPrefix x.P x.θ x.B x.J x.s x.MA x.Mc j).map center)

def root (p : Problem.Raw) : Center := (some (none,Problem.root p),[],[],1)
theorem root_poly : ComputableInPolyTime root Problem.encRaw encCenter := by
  have hn : ComputableInPolyTime (fun _ : Problem.Raw => none) Problem.encRaw encOpt := const none
  exact ((optionSome (encProd encOpt encUnary)).comp (hn.prod Problem.rootPoly)).prod
    (const ([],[],1))

def start (x : Input) : Tape := (0,[root x.1])
theorem start_poly : ComputableInPolyTime start encInput encTape := by
  have hx : ComputableInPolyTime id encInput encInput := id'
  have hz : ComputableInPolyTime (fun _ : Input => 0) encInput encUnary := const 0
  exact hz.prod ((cons encCenter).comp ((root_poly.comp hx.fst').prod (const [])))

noncomputable def advance (d : ℕ) (x : Input) (t : Tape) : Tape :=
  (t.1+1,centerStep d x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 t.1 t.2)

theorem advance_eq (x : Task d) (j : ℕ) :
    advance d (input x) (tape x j) = tape x (j+1) := by
  simp only [advance,input,tape,centerStep_eq x.hd x.P x.θ x.B x.J x.s x.MA x.Mc j x.hm,prefix_succ]

theorem advance_poly (d : ℕ) :
    ComputableInPolyTime (fun p : Input × Tape => advance d p.1 p.2)
      (encProd encInput encTape) encTape := by
  have hx := ComputableInPolyTime.fst encInput encTape
  have ht := ComputableInPolyTime.snd encInput encTape
  have hn := hx.snd'.snd'.snd'
  exact (unary_add' ht.fst' (const 1)).prod (centerStep_poly d hx.fst' hx.snd'.fst' hx.snd'.snd'.fst'
    hn.fst' hn.snd'.fst' hn.snd'.snd'.fst' hn.snd'.snd'.snd' ht.fst' ht.snd')

theorem trace_exists (d : ℕ) :
    Realize encInput (input (d := d)) encTape (fun x => tape x x.s) := by
  let L := fun x : Task d => (encInput (input x)).length
  have hi : ComputableInPolyTime id encInput encInput := id'
  have hx := Realize.raw (input (d := d)) encInput
  have hn : PolyBounded L (fun x => x.n) := by
    simpa only [L,input,id_eq,Problem.size_eq] using
      ((hx.post hi.fst').post Problem.sizePoly).unaryAmount
  have hs : Realize encInput input encUnary (fun x : Task d => x.s) :=
    hx.post hi.snd'.snd'.snd'.snd'.fst'
  have hm : PolyBounded L (fun x => x.Mc) :=
    (hx.post hi.snd'.snd'.snd'.snd'.snd'.snd').unaryAmount
  have hw := cap_poly d hn hs.unaryAmount hm
  obtain ⟨p,hp⟩ := ((((PolyBounded.const 2).mul hs.unaryAmount).add hw).add (.const 1)).exists_polynomial
  refine Realize.trace (state := tape) hs ⟨_,start_poly,fun _ => rfl⟩
    ⟨_,advance_poly d,fun z => advance_eq z.1.1 z.1.2⟩ p ?_
  intro x j hj
  refine le_trans ?_ (hp x)
  have hb := length_bound x.P x.θ x.B x.J x.s x.MA x.Mc x.hd x.hc j hj
  simp only [encTape,tape,length_encProd,encUnary_apply,List.length_replicate]
  omega
end Centers

noncomputable def centers (d : ℕ) (p : Problem.Raw) (θ B : ℚ) (J MA Mc s : ℕ) : List Center :=
  (Classical.choose (Centers.trace_exists d) (p,θ,B,J,s,MA,Mc)).2

theorem centers_eq {d n : ℕ} (hd : 1 ≤ d) (P : DirectedProblem (Fin n) d) (θ B : ℚ)
    (J MA Mc s : ℕ) (hm : 0 < MA) (hc : 0 < Mc) :
    centers d (Problem.pack P) θ B J MA Mc s = (centres P θ B J MA Mc s).map center := by
  have he := (Classical.choose_spec (Centers.trace_exists d)).2 ⟨n,P,θ,B,J,s,MA,Mc,hd,hm,hc⟩
  exact congrArg Prod.snd he

theorem centers_poly (d : ℕ) {X : Type} {e : X ↪ List Bool} {p : X → Problem.Raw}
    {θ B : X → ℚ} {J MA Mc s : X → ℕ}
    (hp : ComputableInPolyTime p e Problem.encRaw)
    (hθ : ComputableInPolyTime θ e encRat) (hB : ComputableInPolyTime B e encRat)
    (hJ : ComputableInPolyTime J e encUnary) (hMA : ComputableInPolyTime MA e encUnary)
    (hMc : ComputableInPolyTime Mc e encUnary) (hs : ComputableInPolyTime s e encUnary) :
    ComputableInPolyTime (fun x => centers d (p x) (θ x) (B x) (J x) (MA x) (Mc x) (s x))
      e (encList encCenter) :=
  ((Classical.choose_spec (Centers.trace_exists d)).1.comp
    (hp.prod (hθ.prod (hB.prod (hJ.prod (hs.prod (hMA.prod hMc))))))).snd'

#print axioms centers_eq
#print axioms centers_poly
end FPTASBoth.HardInput.CIT
