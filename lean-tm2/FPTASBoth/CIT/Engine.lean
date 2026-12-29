import FPTASBoth.CIT.TraceSize
import FPTASBoth.CIT.Transitions
import FPTASBoth.CIT.Pool
import FPTASBoth.Loop

/-! The same raw trace for all three final integrands. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN
namespace FPTASBoth.HardInput.CIT
namespace Engine
abbrev Input := Model × ℕ × ℕ
abbrev encInput := encProd encModel (encProd encUnary encUnary)
abbrev Tape := ℕ × List Record
abbrev encTape := encProd encUnary (encList encRecord)

structure Task (d : ℕ) where
  n : ℕ
  P : DirectedProblem (Fin n) d
  c : CSpec (Fin n) d
  k : ℕ
  h : ℕ
  M : ℕ
  hd : 1 ≤ d
  hm : 0 < M
  fin : CSt (Fin n) c.J k → ℚ

variable {d : ℕ}
def input (x : Task d) : Input := (model x.P x.c x.k,x.h,x.M)
def tape (x : Task d) (j : ℕ) : Tape :=
  (j,(history x.P x.c x.k x.h x.fin x.M j).map record)

def start (x : Input) : Tape :=
  (0,[((some (none,Problem.root x.1.1),0,0,0),[],1,1)])

def advance (d : ℕ) (x : Input) (t : Tape) : Tape :=
  (t.1+1,herdGroups d x.1 x.2.2 (x.2.1-(t.1+1)) (t.2.flatMap (extend d x.1)))

theorem start_poly : ComputableInPolyTime start encInput encTape := by
  have hx : ComputableInPolyTime id encInput encInput := id'
  have hz : ComputableInPolyTime (fun _ : Input => 0) encInput encUnary := const 0
  have hc : ComputableInPolyTime (fun _ : Input => ([],1,1)) encInput encChoice := const _
  have hno : ComputableInPolyTime (fun _ : Input => none) encInput encOpt := const none
  have hδ := (optionSome (encProd encOpt encUnary)).comp
    (hno.prod (Problem.rootPoly.comp hx.fst'.fst'))
  have hs := hδ.prod (hz.prod (hz.prod hz))
  exact hz.prod ((cons encRecord).comp ((hs.prod hc).prod (const [])))

theorem advance_eq (x : Task d) (j : ℕ) :
    advance d (input x) (tape x j) = tape x (j+1) := by
  let l := history x.P x.c x.k x.h x.fin x.M j
  let I := cInst x.P x.c x.k x.h x.fin
  have he : (l.map record).flatMap (extend d (model x.P x.c x.k)) =
      (l.flatMap (EngA.extend I j)).map fun a => (state a.1,choice a.2) := by
    rw [List.flatMap_map,List.map_flatMap]
    exact List.flatMap_congr fun u _ => extend_eq x.P x.c x.k x.h x.fin j u
  change (j+1,herdGroups d (model x.P x.c x.k) x.M (x.h-(j+1))
    ((l.map record).flatMap (extend d (model x.P x.c x.k)))) =
    (j+1,(EngA.step I x.M j (x.h-(j+1)) l).map record)
  rw [he,herdGroups_eq x.P x.c x.k x.h x.fin]
  rfl

theorem advance_poly (d : ℕ) :
    ComputableInPolyTime (fun p : Input × Tape => advance d p.1 p.2)
      (encProd encInput encTape) encTape := by
  have hx := ComputableInPolyTime.fst encInput encTape
  have ht := ComputableInPolyTime.snd encInput encTape
  have hi := unary_add' ht.fst' (const 1)
  have he := flatMapWithInput (f := fun x : Input × Tape => extend d x.1.1) ht.snd'
    (extend_poly d (hx.fst'.comp (ComputableInPolyTime.fst (encProd encInput encTape) encRecord))
      (ComputableInPolyTime.snd (encProd encInput encTape) encRecord))
  exact hi.prod (herdGroups_poly d hx.fst' hx.snd'.snd' (unary_sub' hx.snd'.fst' hi) he)

theorem tape_bound (d : ℕ) :
    ∃ p : Polynomial ℕ, ∀ x : Task d, ∀ j ≤ x.h,
      (encTape (tape x j)).length ≤ p.eval (encInput (input x)).length := by
  let L := fun x : Task d => (encInput (input x)).length
  have hx := Realize.raw (input (d := d)) encInput
  have hm := hx.post (ComputableInPolyTime.fst encModel (encProd encUnary encUnary))
  have hr := hx.post (ComputableInPolyTime.snd encModel (encProd encUnary encUnary))
  have hp := hm.post (ComputableInPolyTime.fst Problem.encRaw (encProd encSpec encUnary))
  have hn : PolyBounded L (fun x => x.n) := by
    simpa only [L,input,model,Problem.size_eq] using (hp.post Problem.sizePoly).unaryAmount
  have hs := hm.post (ComputableInPolyTime.snd Problem.encRaw (encProd encSpec encUnary))
  have hJ : PolyBounded L (fun x => x.c.J) :=
    (hs.post (ComputableInPolyTime.fst encSpec encUnary).fst').unaryAmount
  have hk : PolyBounded L (fun x => x.k) :=
    (hs.post (ComputableInPolyTime.snd encSpec encUnary)).unaryAmount
  have hh : PolyBounded L (fun x => x.h) :=
    (hr.post (ComputableInPolyTime.fst encUnary encUnary)).unaryAmount
  have hM : PolyBounded L (fun x => x.M) :=
    (hr.post (ComputableInPolyTime.snd encUnary encUnary)).unaryAmount
  have hc : PolyBounded L (fun x => countBound x.n x.c.J x.k) :=
    (((hn.add (.const 1)).mul hn).add (.const 1)).mul
      ((hJ.add (.const 2)).mul ((hJ.add (.const 2)).mul (hk.add (.const 2))))
  have hw : PolyBounded L (fun x => recCap x.n d x.c.J x.k x.h x.M) := by
    have ha := (PolyBounded.const 20).mul (((hn.add hJ).add hk).add (.const 4))
    have hb := (PolyBounded.const 2).mul
      ((hh.mul (.const (d+1))).mul (((PolyBounded.const 2).mul hn).add (.const 1)))
    have hg := (PolyBounded.const 4).mul
      ((hh.mul ((PolyBounded.const (CritFPTAS.CITN.nL d)).add hM)).add (.const 1))
    exact ((ha.add hb).add hg).add (.const 12)
  have ht : PolyBounded L (fun x => historyCap x.n d x.c.J x.k x.h x.M) :=
    ((hc.mul hM).add (.const 1)).mul (((PolyBounded.const 2).mul hw).add (.const 1))
  obtain ⟨p,hp⟩ := ((((PolyBounded.const 2).mul hh).add ht).add (.const 1)).exists_polynomial
  refine ⟨p,fun x j hj => le_trans ?_ (hp x)⟩
  have hb := history_size x.P x.c x.k x.h x.fin x.M x.hd x.hm j hj
  simp only [encTape,tape,length_encProd,encUnary_apply,List.length_replicate]
  omega

theorem trace_exists (d : ℕ) :
    Realize encInput (input (d := d)) encTape (fun x => tape x x.h) := by
  obtain ⟨p,hp⟩ := tape_bound d
  have h := (ComputableInPolyTime.snd encModel (encProd encUnary encUnary)).fst'
  exact Realize.trace (n := Task.h) (state := tape)
    ⟨_,h,fun _ => rfl⟩ ⟨_,start_poly,fun _ => rfl⟩
    ⟨_,advance_poly d,fun z => advance_eq z.1.1 z.1.2⟩ p hp

noncomputable def execute (d : ℕ) := Classical.choose (trace_exists d)
theorem execute_poly (d : ℕ) : ComputableInPolyTime (execute d) encInput encTape :=
  (Classical.choose_spec (trace_exists d)).1
theorem execute_eq (x : Task d) : execute d (input x) = tape x x.h :=
  (Classical.choose_spec (trace_exists d)).2 x

end Engine

noncomputable def engine (d : ℕ) (m : Model) (h M : ℕ) (f : State → ℚ) : ℚ :=
  ((Engine.execute d (m,h,M)).2.map fun a => a.2.2.2 * a.2.2.1 * f a.1).sum

theorem engine_eq {d n : ℕ} (hd : 1 ≤ d) (P : DirectedProblem (Fin n) d)
    (c : CSpec (Fin n) d) (k h M : ℕ) (hm : 0 < M) (fin : CSt (Fin n) c.J k → ℚ)
    (f : State → ℚ) (hf : ∀ u, f (state u) = fin u) :
    engine d (model P c k) h M f = EngA.engA (cInst P c k h fin) M [cStart P c.J k] := by
  have he := Engine.execute_eq (d := d) ⟨n,P,c,k,h,M,hd,hm,fin⟩
  simp only [Engine.input,Engine.tape] at he
  have hl : EngA.runFrom (cInst P c k h fin) M 0 h [cStart P c.J k] =
      history P c k h fin M h := history_eq P c k h fin M 0 h (Nat.zero_add _)
  rw [engine,he,EngA.engA]
  change _ = ((EngA.runFrom (cInst P c k h fin) M 0 h [cStart P c.J k]).map
    fun a => a.m * a.w * fin a.u).sum
  rw [hl]
  simp only [List.map_map,Function.comp_def,record,hf]

theorem engine_poly (d : ℕ) {X : Type} {e : X ↪ List Bool} {m : X → Model}
    {h M : X → ℕ} {f : X → State → ℚ}
    (hm : ComputableInPolyTime m e encModel)
    (hh : ComputableInPolyTime h e encUnary)
    (hM : ComputableInPolyTime M e encUnary)
    (hf : ComputableInPolyTime (fun z : X × State => f z.1 z.2) (encProd e encState) encRat) :
    ComputableInPolyTime (fun x => engine d (m x) (h x) (M x) (f x)) e encRat := by
  have hl := ((Engine.execute_poly d).comp (hm.prod (hh.prod hM))).snd'
  have hx := ComputableInPolyTime.fst e encRecord
  have ha := ComputableInPolyTime.snd e encRecord
  exact rat_sum.comp (mapWithInput
    (f := fun x (a : Record) => a.2.2.2 * a.2.2.1 * f x a.1) hl
    (rat_mul' (rat_mul' ha.snd'.snd'.snd' ha.snd'.snd'.fst') (hf.comp (hx.prod ha.fst'))))

#print axioms engine_eq
#print axioms engine_poly
end FPTASBoth.HardInput.CIT
