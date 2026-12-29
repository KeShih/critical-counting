import DegreeFree.Machine.Size
import DegreeFree.Machine.SplicePoly
import DegreeFree.Machine.Compress

/-! Repeat a single pass or take update, with the same input board
and oracle for every iteration of this inner loop. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Mixture
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.Uniform

abbrev JobCode := Input × ℕ
abbrev encJob := encProd encInput encUnary
abbrev LevelState := ℕ × Board
abbrev encLevelState := encProd encUnary encBoard
abbrev StepCode := JobCode × LevelState
abbrev encStep := encProd encJob encLevelState
abbrev RowCode := StepCode × Addr
abbrev encRow := encProd encStep encAddr
abbrev RetryCode := RowCode × Bool
abbrev encRetry := encProd encRow encBool

structure Retry where
  x : Input
  e : Ix x
  h : ℕ
  v : Layer x
  k : Cell x
  b : Bool

namespace Retry

def data (r : Retry) : RetryCode :=
  ((((r.x,r.e.val),r.h,board r.x r.v),addr r.k),r.b)

def tape (r : Retry) (i : ℕ) :=
  packMix (branch r.x (oracle r.x r.e r.h r.k) r.k r.v r.b i)

def advance (E : Engine) (y : RetryCode) (m : Mix Port) :=
  let x := y.1.1.1.1
  let k := y.1.2
  E.reduce x y.1.1.1.2 y.1.1.2.1 k (changeAt x k y.1.1.2.2 y.2 m)

theorem advance_poly (E : Engine) :
    ComputableInPolyTime (fun z : RetryCode × Mix Port => advance E z.1 z.2)
      (encProd encRetry encMix) encMix := by
  have hy := ComputableInPolyTime.fst encRetry encMix
  have hm := ComputableInPolyTime.snd encRetry encMix
  have hx := hy.fst'.fst'.fst'.fst'
  have hv := hy.fst'.fst'.snd'
  have hk := hy.fst'.snd'
  exact E.reduce_poly hx hy.fst'.fst'.fst'.snd' hv.fst' hk
    (changeAt_poly hx hk hv.snd' hy.snd' hm)

theorem advance_eq (E : Engine) (r : Retry) (i : ℕ) :
    advance E r.data (r.tape i) = r.tape (i+1) := by
  simp only [advance,data,tape,changeAt_eq,E.reduce_eq]
  rfl

theorem init : Realize encRetry data encMix (fun r => r.tape 0) := by
  refine ⟨fun _ => blank,const _,?_⟩
  intro r
  rfl

theorem transition (E : Engine) :
    Realize (encProd encRetry encMix)
      (fun z : {z : Retry × ℕ // z.2 < repeats z.1.x} => (z.val.1.data, z.val.1.tape z.val.2))
      encMix (fun z => z.val.1.tape (z.val.2+1)) :=
  ⟨_,advance_poly E,fun z => advance_eq E z.val.1 z.val.2⟩

theorem realize (E : Engine) :
    Realize encRetry data encMix (fun r => r.tape (repeats r.x)) := by
  have hy : ComputableInPolyTime id encRetry encRetry := id'
  have hx := hy.fst'.fst'.fst'.fst'
  refine Realize.traceU (eA := encRetry) (ρ := data) (eS := encMix) (state := tape) (n := fun r => repeats r.x)
    ⟨_,repeats_poly.comp hx,fun _ => rfl⟩ init
    (transition E) (mixCap_poly.comp hx) ?_
  exact fun r i _ => branch_length r.x (oracle r.x r.e r.h r.k) r.k r.v r.b i

#print axioms realize
end Retry
end FPTASBoth.Ising.Uniform
