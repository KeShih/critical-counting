import DegreeFree.Machine.Marks

/-! Simulate both updates at an address using the previous table and
the current signed-list iterate. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Slot
open CriticalCounting.Threshold.Spin.Mixture
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.Uniform

abbrev Board := Tab (Mix Port)
abbrev encBoard := encTab encMix
abbrev Layer (x : Input) := Deck (Ix x) (block x)
abbrev Measure (x : Input) := Mix (Point x)

def board (x : Input) (v : Layer x) := dump x (packMix ∘ v)

def rate (x : Input) (i : ℕ) := Paper.coupling (DP.atRow x.2.1 i).2.2

theorem rate_eq (x : Input) (i : Ix x) : rate x i.val = interaction x i := by
  simp [rate,DP.atRow,interaction]

def pass (x : Input) (k : Addr) (T : Board) (m : Mix Port) :=
  let v := ahead blank x T k
  trim (network ℕ) ((scan x k).elim v fun b =>
    cut (pairList b).toFinset true (opp b) (((block x:ℚ) - k.2.2 - 1) * rate x b.1) v m)

def take (x : Input) (k : Addr) (T : Board) (m : Mix Port) :=
  let v := mean (block x) (group [] x T (nextPort x k))
  let p := seen x k.1 k.2.1 k.2.2
  trim (network ℕ) ((scan x k).elim blank fun b =>
    put b true (mulR ((block x:ℚ) * rate x b.1)
      (cut (p ++ pairList b).toFinset false k.1 1 v m)))

def changeAt (x : Input) (k : Addr) (T : Board) (b : Bool) (m : Mix Port) :=
  if b then take x k T m else pass x k T m

def edit (x : Input) (k : Cell x) (v : Layer x) (b : Bool) : Measure x → Measure x :=
  if b then (program x).across v k else (program x).earlier v k

theorem pass_eq (x : Input) (k : Cell x) (v : Layer x) (m : Measure x) :
    pass x (addr k) (board x v) (packMix m) = packMix ((program x).earlier v k m) := by
  have ha : ahead blank x (board x v) (addr k) = packMix (leftChild v k) :=
    ahead_eq packMix blank x v k
  simp only [pass,ha,Program.earlier,program,passUpdate,scan_eq]
  cases (layout x).slot k with
  | none => exact trim_pack _
  | some b =>
    simp only [Option.map_some,Option.elim_some]
    rw [show (port b).1 = b.1.val from rfl,rate_eq]
    have h := cut_pack (fun a => pairList_iff a b) true (opp b)
      (((block x:ℚ)-k.2.2.val-1)*interaction x b.1) (leftChild v k) m
    exact (congrArg (trim (network ℕ)) h).trans (trim_pack _)

theorem restart_eq (x : Input) (v : Layer x) (a : Point x) :
    mean (block x) (group [] x (board x v) (port a)) =
      packMix (rootMix v a) := by
  rw [board,group_eq,mean_pack]
  rfl

theorem take_eq (x : Input) (k : Cell x) (v : Layer x) (m : Measure x) :
    take x (addr k) (board x v) (packMix m) = packMix ((program x).across v k m) := by
  have ha : mean (block x) (group [] x (board x v) (nextPort x (addr k))) =
      packMix ((layout x).rightChild v k) := by
    rw [nextPort_eq]
    exact restart_eq x v _
  simp only [take,ha,Program.across,program,takeUpdate,scan_eq]
  cases (layout x).slot k with
  | none => exact trim_pack blank
  | some b =>
    have hc (a : Point x) : port a ∈ seen x (port k.1) (addr k).2.1 (addr k).2.2 ++
        pairList (port b) ↔ a ∈ (layout x).marks k.1 k.2.1 k.2.2.val ∪ both b := by
      rw [List.mem_append,pairList_iff,Finset.mem_union]
      exact or_congr (seen_iff x k.1 a k.2.1 k.2.2.isLt.le) Iff.rfl
    simp only [Option.map_some,Option.elim_some]
    rw [show (port b).1 = b.1.val from rfl,rate_eq,show (addr k).1 = port k.1 from rfl]
    have h := cut_pack hc false k.1 1 ((layout x).rightChild v k) m
    rw [h,mulR_pack,put_pack,trim_pack]

theorem changeAt_eq (x : Input) (k : Cell x) (v : Layer x) (b : Bool) (m : Measure x) :
    changeAt x (addr k) (board x v) b (packMix m) = packMix (edit x k v b m) := by
  cases b
  · exact pass_eq _ _ _ _
  · exact take_eq _ _ _ _

#print axioms changeAt_eq
end FPTASBoth.Ising.Uniform
