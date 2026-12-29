import FPTASBoth.CIT.AvoidSize
import FPTASBoth.CIT.Transitions
import FPTASBoth.Loop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum

/-! Forward sparse avoidance for the capped walk. The raw iteration keeps
the previous row if a candidate row is too long. On an encoded instance the
bound holds at each horizon, irrespective of the final scoring function. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN
open CriticalCounting.Walks.HardCore.Sample (groupK)

namespace FPTASBoth.HardInput.CIT

variable {n d J K : ℕ}

namespace Avoid

def move (d : ℕ) (m : Model) (F : List ℕ) (p : Entry) : Row :=
  (List.finRange (CritFPTAS.CITN.nL d)).flatMap fun l =>
    let a := transition d m p.1 l.val
    if hit a.2.1 F then [] else [(a.1,p.2 / (CritFPTAS.CITN.nL d : ℚ))]

def update (d : ℕ) (m : Model) (F : List ℕ) (l : Row) : Row :=
  EngA.mergeR (l.flatMap (move d m F))

def limit (d : ℕ) (m : Model) (r : ℕ) :=
  bound (Problem.size m.1) m.2.1.1 m.2.2 (CritFPTAS.CITN.nL d) r

def step (d : ℕ) (m : Model) (F : List ℕ) (r : ℕ) (l : Row) : Row :=
  let l' := update d m F l
  if decide ((encRow l').length ≤ limit d m r) then l' else l

def run (d : ℕ) (m : Model) (s : State) (F : List ℕ) (r : ℕ) : ℕ → Row
  | 0 => [(s,1)]
  | i+1 => step d m F r (run d m s F r i)

theorem merge_eq (l : List (CSt (Fin n) J K × ℚ)) :
    EngA.mergeR (l.map pack) = (EngA.mergeR l).map pack := by
  have hg : groupK (l.map pack) = (groupK l).map (fun a => (state a.1,a.2)) := by
    have h := group_map state_injective id l
    simp only [id_eq,List.map_id] at h
    exact h
  unfold EngA.mergeR
  rw [hg,List.map_map,List.map_map] <;> rfl

theorem move_eq (P : DirectedProblem (Fin n) d) (c : CSpec (Fin n) d) (k h : ℕ)
    (fin : CSt (Fin n) c.J k → ℚ) (F : List (Fin n)) (p : CSt (Fin n) c.J k × ℚ) :
    move d (model P c k) (F.map Fin.val) (pack p) =
      (EngA.avoidMove (cInst P c k h fin) F p).map pack := by
  rw [move,EngA.avoidMove,List.map_flatMap]
  apply List.flatMap_congr
  intro l _
  simp only [pack,transition_eq,arc,hit_eq,cInst]
  split <;> simp [*,pack]

theorem update_eq (P : DirectedProblem (Fin n) d) (c : CSpec (Fin n) d) (k h : ℕ)
    (fin : CSt (Fin n) c.J k → ℚ) (F : List (Fin n)) (l : List (CSt (Fin n) c.J k × ℚ)) :
    update d (model P c k) (F.map Fin.val) (l.map pack) =
      (EngA.avoidStep (cInst P c k h fin) F l).map pack := by
  rw [update,EngA.avoidStep,← merge_eq,List.flatMap_map,List.map_flatMap]
  apply congrArg EngA.mergeR
  exact List.flatMap_congr (fun p _ => move_eq P c k h fin F p)

theorem run_eq (P : DirectedProblem (Fin n) d) (c : CSpec (Fin n) d) (k h : ℕ)
    (fin : CSt (Fin n) c.J k → ℚ) (u : CSt (Fin n) c.J k) (F : List (Fin n))
    {i r : ℕ} (hi : i ≤ r) :
    run d (model P c k) (state u) (F.map Fin.val) r i =
      (EngA.avoidRow (cInst P c k h fin) F u i).map pack := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hl : (encRow ((EngA.avoidRow (cInst P c k h fin) F u (i+1)).map pack)).length ≤
        limit d (model P c k) r := by
      simp only [limit,model,spec,Problem.size_eq]
      exact row_length (cInst P c k h fin) F u hi
    rw [EngA.avoidRow] at hl ⊢
    rw [run,ih (Nat.le_of_succ_le hi)]
    simp only [step,update_eq P c k h fin F,decide_eq_true hl,if_true]

/-- On malformed inputs the initial state can be arbitrarily long compared
to the dimensions in the model, so charge it separately. -/
theorem run_length (d : ℕ) (m : Model) (s : State) (F : List ℕ) (r i : ℕ) :
    (encRow (run d m s F r i)).length ≤ limit d m r + (encRow [(s,1)]).length := by
  induction i with
  | zero => exact Nat.le_add_left _ _
  | succ i ih =>
    rw [run]
    simp only [step]
    split
    · rename_i h
      exact (of_decide_eq_true h).trans (Nat.le_add_right _ _)
    · exact ih

section Cost

variable {X : Type} {e : X ↪ List Bool} {m : X → Model} {s : X → State}
  {F : X → List ℕ} {r : X → ℕ} {p : X → Entry} {l : X → Row}

theorem init_poly (hs : ComputableInPolyTime s e encState) :
    ComputableInPolyTime (fun x => [(s x,(1:ℚ))]) e encRow :=
  (ComputableInPolyTime.cons encEntry).comp ((hs.prod (const 1)).prod (const []))

theorem merge_poly (hl : ComputableInPolyTime l e encRow) :
    ComputableInPolyTime (fun x => EngA.mergeR (l x)) e encRow := by
  have ha := ComputableInPolyTime.fst encState (encList encRat)
  have hb := ComputableInPolyTime.snd encState (encList encRat)
  exact (ComputableInPolyTime.map (ha.prod (rat_sum.comp hb))).comp (group_poly hl)

theorem move_poly (d : ℕ) (hm : ComputableInPolyTime m e encModel)
    (hf : ComputableInPolyTime F e (encList encUnary)) (hp : ComputableInPolyTime p e encEntry) :
    ComputableInPolyTime (fun x => move d (m x) (F x) (p x)) e encRow := by
  unfold move
  refine flatMapConst (List.finRange (CritFPTAS.CITN.nL d)) (f := fun x l =>
    let a := transition d (m x) (p x).1 l.val
    if hit a.2.1 (F x) then [] else [(a.1,(p x).2 / (CritFPTAS.CITN.nL d : ℚ))]) ?_
  intro l _
  have ha := transition_poly d hm hp.fst' (const l.val)
  have hw := rat_div' hp.snd' (const (CritFPTAS.CITN.nL d : ℚ))
  exact ComputableInPolyTime.ite (hit_poly ha.snd'.fst' hf) (const [])
    ((ComputableInPolyTime.cons encEntry).comp ((ha.fst'.prod hw).prod (const [])))

theorem update_poly (d : ℕ) (hm : ComputableInPolyTime m e encModel)
    (hf : ComputableInPolyTime F e (encList encUnary)) (hl : ComputableInPolyTime l e encRow) :
    ComputableInPolyTime (fun x => update d (m x) (F x) (l x)) e encRow := by
  have hx := ComputableInPolyTime.fst e encEntry
  have hp := ComputableInPolyTime.snd e encEntry
  exact merge_poly (flatMapWithInput (f := fun x => move d (m x) (F x)) hl
    (move_poly d (hm.comp hx) (hf.comp hx) hp))

theorem limit_poly (d : ℕ) (hm : ComputableInPolyTime m e encModel)
    (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun x => limit d (m x) (r x)) e encUnary :=
  bound_poly (CritFPTAS.CITN.nL d) (Problem.sizePoly.comp hm.fst') hm.snd'.fst'.fst' hm.snd'.snd' hr

theorem step_poly (d : ℕ) (hm : ComputableInPolyTime m e encModel)
    (hf : ComputableInPolyTime F e (encList encUnary)) (hr : ComputableInPolyTime r e encUnary)
    (hl : ComputableInPolyTime l e encRow) :
    ComputableInPolyTime (fun x => step d (m x) (F x) (r x) (l x)) e encRow := by
  have hu := update_poly d hm hf hl
  exact ComputableInPolyTime.ite
    (unary_le' ((encoding_length encRow).comp hu) (limit_poly d hm hr)) hu hl

theorem run_bound (d : ℕ) (hm : ComputableInPolyTime m e encModel)
    (hs : ComputableInPolyTime s e encState) (hr : ComputableInPolyTime r e encUnary) :
    PolyBounded (fun x => (e x).length)
      (fun x => limit d (m x) (r x) + (encRow [(s x,1)]).length) :=
  (limit_poly d hm hr).polyBounded.add (init_poly hs).polyBounded_length

theorem run_poly (d : ℕ) (hm : ComputableInPolyTime m e encModel)
    (hs : ComputableInPolyTime s e encState) (hf : ComputableInPolyTime F e (encList encUnary))
    (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun x => run d (m x) (s x) (F x) (r x) (r x)) e encRow := by
  obtain ⟨Q,hQ⟩ := (run_bound d hm hs hr).exists_polynomial
  have hx := ComputableInPolyTime.fst e encRow
  have hl := ComputableInPolyTime.snd e encRow
  have ht := step_poly d (hm.comp hx) (hf.comp hx) (hr.comp hx) hl
  apply Realize.finish
  exact Realize.trace (ρ := id) (eA := e) (eS := encRow) (n := r)
    (state := fun x => run d (m x) (s x) (F x) (r x))
    ⟨_,hr,fun _ => rfl⟩ ⟨_,init_poly hs,fun _ => rfl⟩ ⟨_,ht,fun _ => rfl⟩ Q
    (fun x i _ => (run_length d (m x) (s x) (F x) (r x) i).trans (hQ x))

end Cost

end Avoid

def avoid (d : ℕ) (m : Model) (s : State) (F : List ℕ) (r : ℕ) : ℚ :=
  ((Avoid.run d m s F r r).map Prod.snd).sum

theorem avoid_eq (P : DirectedProblem (Fin n) d) (c : CSpec (Fin n) d) (k h : ℕ)
    (fin : CSt (Fin n) c.J k → ℚ) (u : CSt (Fin n) c.J k) (F : List (Fin n)) (r : ℕ) :
    avoid d (model P c k) (state u) (F.map Fin.val) r = EngA.avoid (cInst P c k h fin) F u r := by
  rw [avoid,Avoid.run_eq P c k h fin u F le_rfl,List.map_map] <;> rfl

theorem avoid_poly {X : Type} {e : X ↪ List Bool} {m : X → Model} {s : X → State}
    {F : X → List ℕ} {r : X → ℕ} (d : ℕ) (hm : ComputableInPolyTime m e encModel)
    (hs : ComputableInPolyTime s e encState) (hf : ComputableInPolyTime F e (encList encUnary))
    (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun x => avoid d (m x) (s x) (F x) (r x)) e encRat :=
  rat_sum.comp ((ComputableInPolyTime.map (ComputableInPolyTime.snd encState encRat)).comp
    (Avoid.run_poly d hm hs hf hr))

#print axioms avoid_eq
#print axioms avoid_poly
end FPTASBoth.HardInput.CIT
