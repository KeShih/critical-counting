import FPTASBoth.HardState
import FPTASBoth.HardParams

/-! The initial pair and the final scalar of a hard-core run. At level
zero every product reduces to the inner product of its endpoints. -/
open CritFPTAS CritFPTAS.MSA
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace FPTASBoth.HardInput.Store
variable {d n : ℕ}

def start (n : ℕ) : State := (List.replicate n [], List.replicate n [])

theorem start_poly : ComputableInPolyTime start encUnary encState := by
  have h : ComputableInPolyTime (fun n : ℕ => List.replicate n ([] : Mix))
      encUnary encLevels :=
    ComputableInPolyTime.replicate ComputableInPolyTime.id' (ComputableInPolyTime.const [])
  exact h.prod h

theorem start_eq (n d : ℕ) :
    start n = state ((LRep.zero,LRep.zero) : LPair (Fin n) d n) := by
  have h : mix (MixRepT.zero : MixRepT (Fin n) d) = [] := by
    simp [mix,MixRepT.zero]
  simp only [state,levels,LRep.zero,h,List.ofFn_const,start]

def inner (c : Comp) : ℚ :=
  ((c.2.2.2.zip c.2.2.1).map (fun p => p.1 * p.2)).sum

def term (p : ℚ × Comp) : ℚ := p.1 * inner p.2
def root (u : Levels) : ℚ := ((u.headD []).map term).sum

theorem inner_poly : ComputableInPolyTime inner encComp encRat := by
  have h : ComputableInPolyTime (fun c : Comp => c) encComp encComp :=
    ComputableInPolyTime.id'
  have hp := h.snd'.snd'
  have hz := (ComputableInPolyTime.zip encRat encRat).comp (hp.snd'.prod hp.fst')
  exact rat_sum.comp ((ComputableInPolyTime.map rat_mul).comp hz)

theorem root_poly : ComputableInPolyTime root encLevels encRat := by
  have ht : ComputableInPolyTime term (encProd encRat encComp) encRat :=
    rat_mul' (ComputableInPolyTime.fst encRat encComp)
      (inner_poly.comp (ComputableInPolyTime.snd encRat encComp))
  have hh : ComputableInPolyTime (fun u : Levels => u.headD []) encLevels encMix :=
    listHeadDWithInput ComputableInPolyTime.id' (ComputableInPolyTime.const [])
  exact rat_sum.comp ((ComputableInPolyTime.map ht).comp hh)

theorem map_array {X Y : Type} (f : Fin n → X) (g : X → Y) :
    (List.ofFn f).map g = List.ofFn fun i => g (f i) := by
  apply List.ext_getElem
  · simp
  · intros; simp

theorem inner_eq (c : CPRepT (Fin n) d) :
    inner (comp c) = ∑ i, c.v i * c.u i := by
  have he : (List.ofFn c.v).zip (List.ofFn c.u) =
      List.ofFn (fun i => (c.v i,c.u i)) := by
    apply List.ext_getElem
    · simp
    · intros; simp
  simp only [inner,comp,he,map_array,Fin.sum_ofFn]

theorem read_eq (x : MixRepT (Fin n) d) :
    ((mix x).map term).sum = x.rootVal := by
  simp only [mix,map_array,Fin.sum_ofFn,term,inner_eq,MixRepT.rootVal]

theorem root_eq (x : LRep (Fin n) d n) : root (levels x) = x.rootVal := by
  cases n with
  | zero => simp [root,levels,LRep.rootVal]
  | succ k =>
    rw [root,levels,List.ofFn_succ,List.headD_cons,read_eq,LRep.rootVal,dif_pos (Nat.succ_pos k)]
    rfl

end FPTASBoth.HardInput.Store
