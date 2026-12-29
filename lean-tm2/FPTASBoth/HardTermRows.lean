import FPTASBoth.HardTermPoly

/-! Build the actual term data from an input row, including its scaled
iterate, the cardinality of the remaining set and the common accuracy.
No support enumeration or table of jobs is supplied as raw input. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (epsN LPair scalePairL)
open CritFPTAS.MSA (MSAConsts)
open CritFPTAS.MSARun (TSpec termSpecsM locC tabsR sEsR)
namespace FPTASBoth.HardInput.Store.Terms
open Kron (spec encSpec)

variable {d : ℕ} (K : MSAConsts d)

def scaled (z : Row K) : LPair (Fin (visit K z).x.n) d (visit K z).x.n :=
  let a := visit K z
  scalePairL (K.c.R d a.x.n (epsN a.x.m)) (layers K a (iteration K z))

def eta (z : Row K) : ℚ :=
  let a := visit K z
  K.c.etaLT d a.x.n (epsN a.x.m)

def specs (b : Bool) (z : Row K) : List (TSpec (Fin (visit K z).x.n) d) :=
  (termSpecsM (locC K.tab) K.hd (problem (visit K z)).S.card (scaled K z) z.2.val b).val

def precision (b : Bool) (z : Row K) : ℚ :=
  Block.tolerance (eta K z) ((specs K b z).map fun s => s.σ)

def arg (b : Bool) (z : Row K) (s : TSpec (Fin (visit K z).x.n) d) : Arg :=
  let a := visit K z
  (Kron.actual (problem a) (tabsR K (Fin a.x.n) (problem a) a.x.n (epsN a.x.m))
    z.2.val b s, precision K b z)

theorem scaled_realize :
    Realize encRow (rowInput K) encState (fun z => state (scaled K z)) := by
  have hz := ComputableInPolyTime.fst encTurn encUnary
  have hr := (Params.argsBinary K.c d).snd'.fst'.comp hz.fst'
  refine ⟨_,scaleState_poly hr hz.snd',fun z => ?_⟩
  exact scaleState_eq (K.c.R d (visit K z).x.n (epsN (visit K z).x.m))
    (layers K (visit K z) (iteration K z))

theorem eta_realize : Realize encRow (rowInput K) encRat (eta K) :=
  ⟨_,(Params.argsBinary K.c d).snd'.snd'.snd'.fst'.comp
    (ComputableInPolyTime.fst encTurn encUnary).fst',fun _ => rfl⟩

theorem problem_realize :
    Realize encRow (rowInput K) Problem.encRaw (fun z => Problem.pack (problem (visit K z))) :=
  ⟨_,(Problem.preprocessPoly d).comp (ComputableInPolyTime.fst encTurn encUnary).fst',
    fun z => Problem.preprocess_eq (visit K z)⟩

theorem specs_realize (b : Bool) :
    Realize encRow (rowInput K) (encList encSpec) (fun z => (specs K b z).map spec) := by
  obtain ⟨g,hg,eg⟩ := problem_realize K
  obtain ⟨u,hu,eu⟩ := scaled_realize K
  have hc := length_list' (Problem.remainingPoly.comp hg)
  refine ⟨_,enumerate_poly K.tab K.hd b hc hu (ComputableInPolyTime.snd encTurn encUnary),?_⟩
  intro z
  change enumerate K.tab K.hd (Problem.remaining (g (rowInput K z))).length
    (u (rowInput K z)) z.2.val b = _
  rw [eg z, Problem.card_eq, eu z, enumerate_eq] <;> rfl

theorem precision_realize (b : Bool) :
    Realize encRow (rowInput K) encRat (precision K b) := by
  obtain ⟨u,hu,eu⟩ := eta_realize K
  obtain ⟨p,hp,ep⟩ := specs_realize K b
  refine ⟨_,accuracy_poly hu hp,fun z => ?_⟩
  rw [eu z, ep z, accuracy, List.map_map] <;> rfl

theorem arguments_realize (b : Bool) :
    Realize encRow (rowInput K) (encList encArg)
      (fun z => (specs K b z).map (arg K b z)) := by
  obtain ⟨g,hg,eg⟩ := problem_realize K
  obtain ⟨u,hu,eu⟩ := precision_realize K b
  obtain ⟨p,hp,ep⟩ := specs_realize K b
  refine ⟨_,arguments_poly d b hg (ComputableInPolyTime.snd encTurn encUnary) hu hp,?_⟩
  intro z
  change arguments d (g (rowInput K z)) b z.2.val (u (rowInput K z)) (p (rowInput K z)) = _
  rw [eg z, eu z, ep z, arguments, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [arg, Function.comp_def, Kron.actual_tabsR]

/-- The environment quantifies over a single actual occurrence. The machine
gets just the row and the packed request with its precision. -/
abbrev Member (b : Bool) := Σ z : Row K, {s // s ∈ specs K b z}
abbrev encMember := encProd encRow encArg

def memberInput (b : Bool) (w : Member K b) :=
  (rowInput K w.1,arg K b w.1 w.2.val)

#print axioms scaled_realize
#print axioms specs_realize
#print axioms precision_realize
#print axioms arguments_realize
end FPTASBoth.HardInput.Store.Terms
