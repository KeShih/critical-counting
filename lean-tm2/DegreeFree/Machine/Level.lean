import DegreeFree.Machine.Retry

/-! Use the two branches at every address in the fixed order of keys. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Mixture
open CriticalCounting.Walks.Ising

namespace FPTASBoth.Ising.Uniform

structure Level where
  x : Input
  e : Ix x
  h : ℕ
  v : Layer x

namespace Level

def data (t : Level) : StepCode := ((t.x,t.e.val),t.h,board t.x t.v)
def result (t : Level) := board t.x ((program t.x).step (oracle t.x t.e t.h) t.v)

def fraction (d j : ℕ) : ℚ := ((d:ℚ)-j-1) / ((d:ℚ)-j)

def row (p : RetryCode → Mix Port) (a : RowCode) :=
  combine (fraction (block a.1.1.1) a.2.2.2) (p (a,false)) (p (a,true))

theorem row_poly {p : RetryCode → Mix Port} (hp : ComputableInPolyTime p encRetry encMix) :
    ComputableInPolyTime (row p) encRow encMix := by
  have hy : ComputableInPolyTime id encRow encRow := id'
  have hr := rat_sub' (toQ_poly (block_poly.comp hy.fst'.fst'.fst')) (toQ_poly hy.snd'.snd'.snd')
  have hw := rat_div' (rat_sub' hr (const 1)) hr
  exact combine_poly hw (hp.comp (hy.prod (const false))) (hp.comp (hy.prod (const true)))

theorem realize (E : Engine) : Realize encStep data encBoard result := by
  obtain ⟨p,hp,he⟩ := Retry.realize E
  have hk := ComputableInPolyTime.snd encStep encAddr
  have hl := keys_poly.comp (ComputableInPolyTime.fst encJob encLevelState).fst'
  refine ⟨_,mapWith (hk.prod (row_poly hp)) id' hl,?_⟩
  intro t
  change ((keys t.x).map fun a => (a,row p (t.data,a))) = result t
  rw [keys,List.map_map]
  apply List.map_congr_left
  intro k _
  have hb (b : Bool) : p ((t.data,addr k),b) =
      packMix (branch t.x (oracle t.x t.e t.h k) k t.v b (repeats t.x)) :=
    he ⟨t.x,t.e,t.h,t.v,k,b⟩
  refine Prod.ext rfl ?_
  change row p (t.data,addr k) = _
  rw [row,hb,hb,combine_pack]
  rfl

#print axioms realize
end Level
end FPTASBoth.Ising.Uniform
