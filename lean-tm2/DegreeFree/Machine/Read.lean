import DegreeFree.Machine.Loop
import FPTASBoth.Ising.Read

/-! To read the insertion for edge i, a list stops at its first
edge label outside [0,i). The requested dart is the opposite slot. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Slot
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
open CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.Uniform

def flag (i : ℕ) (p : Signed) : Marker :=
  (!(decide (p.1.1 < i)), decide ((i,false) = p.1), p.2)

def flags (i : ℕ) (m : Mix Port) : MarkedMix :=
  m.map fun p => (p.1,p.2.map (flag i))

theorem read_flags_list {m : ℕ} (i : Fin m) (l : SList (Slot (Fin m))) :
    readList ((packList l).map (flag i.val)) =
      ansQ (network (Fin m)) l (before m i.val)ᶜ (i,false) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨⟨a,b⟩,s⟩
    by_cases h : a.val < i.val
    · have hf : ¬ i ≤ a := not_le_of_gt h
      simpa [readList,packList,flag,port,ansQ,network,before,h,hf] using ih
    · have hf : i ≤ a := Nat.le_of_not_lt h
      simp [readList,score,packList,flag,port,ansQ,network,before,h,hf,sgnK,Fin.ext_iff]

theorem read_flags {m : ℕ} (i : Fin m) (u : Mix (Slot (Fin m))) :
    readMix (flags i.val (packMix u)) =
      mansQ (network (Fin m)) u (before m i.val)ᶜ (i,false) := by
  simp only [readMix,flags,packMix,List.map_map,Function.comp_def,readRow,read_flags_list,mansQ]

theorem flag_poly : ComputableInPolyTime (fun y : ℕ × Signed => flag y.1 y.2)
    (encProd encUnary encSigned) encMarker := by
  have hi := ComputableInPolyTime.fst encUnary encSigned
  have hp := ComputableInPolyTime.snd encUnary encSigned
  have ha := bool_not.comp (unary_lt' hp.fst'.fst' hi)
  have hb := (hi.prod (ComputableInPolyTime.const false)).decide_eq' hp.fst'
  exact ha.prod (hb.prod hp.snd')

theorem flags_poly {A : Type} {e : A ↪ List Bool} {i : A → ℕ} {m : A → Mix Port}
    (hi : ComputableInPolyTime i e encUnary) (hm : ComputableInPolyTime m e encMix) :
    ComputableInPolyTime (fun p => flags (i p) (m p)) e encMarkedMix := by
  have hp := ComputableInPolyTime.snd encUnary encTerm
  have hf := mapWith flag_poly (ComputableInPolyTime.fst encUnary encTerm) hp.snd'
  exact mapWith (hp.fst'.prod hf) hi hm

namespace Job

def get (z : JobCode) (v : Board) :=
  readMix (flags z.2 (mean (block z.1) (group [] z.1 v (z.2,true))))

def ratio (j : Job) :=
  estimate (layout j.x) (interaction j.x) j.x.2.2 j.e (before _ j.e.val)ᶜ

theorem get_eq (j : Job) :
    get j.data j.result = (program j.x).output (j.e,true) (before _ j.e.val)ᶜ := by
  change readMix (flags j.e.val (mean (block j.x)
    (group [] j.x (board j.x (j.atTime 0 (depth j.x))) (port (j.e,true))))) = _
  rw [restart_eq,read_flags,Program.output,height_eq]
  rfl

theorem realize_ratio (E : Engine) : Realize encJob data encRat ratio := by
  obtain ⟨p,hp,he⟩ := realize E
  have hx := ComputableInPolyTime.fst encInput encUnary
  have hi := ComputableInPolyTime.snd encInput encUnary
  have hd := block_poly.comp hx
  have hm := mean_poly hd (group_poly [] hx hp (hi.prod (const true)))
  have hg := readMix_poly.comp (flags_poly hi hm)
  have hr := rat_mul' (toQ_poly hd) (rate_poly hx hi)
  refine ⟨_,rat_add' (const 1) (rat_mul' hr hg),?_⟩
  intro j
  change 1 + (block j.x:ℚ) * rate j.x j.e.val * get j.data (p j.data) = _
  rw [he j,get_eq,rate_eq,ratio,estimate,program_eq]

#print axioms realize_ratio
end Job
end FPTASBoth.Ising.Uniform
