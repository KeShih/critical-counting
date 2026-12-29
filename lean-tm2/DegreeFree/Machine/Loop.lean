import DegreeFree.Machine.Level

/-! The backward sweep saves only the current board and the elapsed
time used for its oracle. The last board uses time zero. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Mixture
open CriticalCounting.Walks.Ising

namespace FPTASBoth.Ising.Uniform

structure Job where
  x : Input
  e : Ix x

namespace Job

def data (j : Job) : JobCode := (j.x,j.e.val)
def atTime (j : Job) (h n : ℕ) := (program j.x).back (oracle j.x j.e) h n
def state (j : Job) (i : ℕ) : LevelState :=
  let h := depth j.x - i
  (h,board j.x (j.atTime h i))
def result (j : Job) := board j.x (j.atTime 0 (depth j.x))
def bound (z : JobCode) := 2 * depth z.1 + 1 + tabSize z.1 (mixCap z.1)

theorem state_length (j : Job) (i : ℕ) : (encLevelState (j.state i)).length ≤ bound j.data := by
  rw [encLevelState,length_encProd]
  simp only [state,encUnary_apply,List.length_replicate]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) _)
    (board_length j.x (oracle j.x j.e) (depth j.x - i) i)

theorem bound_poly : ComputableInPolyTime bound encJob encUnary := by
  have hx := ComputableInPolyTime.fst encInput encUnary
  exact unary_add' (unary_add' (unary_mul' (const 2) (depth_poly.comp hx)) (const 1))
    (tabSize_poly hx (mixCap_poly.comp hx))

theorem init : Realize encJob data encLevelState (fun j => j.state 0) := by
  have hx := ComputableInPolyTime.fst encInput encUnary
  have hk := ComputableInPolyTime.snd encJob encAddr
  have hb0 : ComputableInPolyTime (fun _ : JobCode × Addr => blank) (encProd encJob encAddr) encMix := const _
  have hb := mapWith (hk.prod hb0) id'
    (keys_poly.comp hx)
  refine ⟨_,(depth_poly.comp hx).prod hb,?_⟩
  intro j
  refine Prod.ext rfl ?_
  change ((keys j.x).map fun k => (k,blank)) = board j.x (j.atTime (depth j.x - 0) 0)
  rw [keys,List.map_map]
  rfl

theorem transition (E : Engine) :
    Realize encStep (fun z : {z : Job × ℕ // z.2 < depth z.1.x} =>
      (z.val.1.data,z.val.1.state z.val.2)) encLevelState
      (fun z => z.val.1.state (z.val.2+1)) := by
  obtain ⟨p,hp,he⟩ := Level.realize E
  have hj := ComputableInPolyTime.fst encJob encLevelState
  have hs := ComputableInPolyTime.snd encJob encLevelState
  have hh := unary_sub' hs.fst' (const 1)
  refine ⟨_,hh.prod (hp.comp (hj.prod (hh.prod hs.snd'))),?_⟩
  rintro ⟨⟨j,i⟩,hi⟩
  change i < depth j.x at hi
  let v := j.atTime (depth j.x-i) i
  let h := depth j.x - (i+1)
  have heq : h+1 = depth j.x-i := by unfold h; omega
  have ht := he ⟨j.x,j.e,h,v⟩
  change p (j.data,h,board j.x v) = board j.x ((program j.x).step (oracle j.x j.e h) v) at ht
  change (depth j.x-i-1,p (j.data,depth j.x-i-1,board j.x v)) =
    (h,board j.x (j.atTime h (i+1)))
  rw [show depth j.x-i-1 = h by unfold h; omega,ht,atTime,Program.back,heq]
  rfl

theorem realize (E : Engine) : Realize encJob data encBoard result := by
  have hx := ComputableInPolyTime.fst encInput encUnary
  have hn : Realize encJob data encUnary (fun j => depth j.x) :=
    ⟨_,depth_poly.comp hx,fun _ => rfl⟩
  obtain ⟨p,hp,he⟩ := Realize.traceU (state := state) hn init (transition E)
    bound_poly (fun j i _ => state_length j i)
  refine ⟨_,hp.snd',?_⟩
  intro j
  change (p j.data).2 = _
  rw [he j]
  change board j.x (j.atTime (depth j.x - depth j.x) (depth j.x)) = _
  rw [Nat.sub_self]
  rfl

#print axioms realize
end Job
end FPTASBoth.Ising.Uniform
