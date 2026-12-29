import Ising64.Scan
import Ising64.Center

/-! Form a short rational from the scanned pair of binary prefixes.
Both divisions and both comparisons are included. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Threshold.Spin.Fast CriticalCounting.Threshold.Spin.Fast.Meter
open CriticalCounting.Walks.Cost

def clampM (l u : ℚ) : TimeM ℚ := do
  let b ← leQ 1 u
  let v ← TimeM.charge (if b then 1 else u) 2
  let c ← leQ l v
  TimeM.charge (if c then v else l) 2

@[simp] theorem clampM_val (l u : ℚ) : (clampM l u).val = max l (min 1 u) := by
  simp only [clampM,val_bind,leQ_val,val_charge,decide_eq_true_eq,min_def,max_def]

def clampCost (s : ℕ) := scalar s + (2+(scalar s+2))

theorem clampM_time {l u : ℚ} {s : ℕ} (hl : sizeQ l ≤ 100*s+100) (hu : sizeQ u ≤ 100*s+100) :
    (clampM l u).time ≤ clampCost s := by
  have ho : sizeQ 1 ≤ 100*s+100 := by rw [sizeQ_one]; omega
  have hv : sizeQ (if (1:ℚ) ≤ u then 1 else u) ≤ 100*s+100 := by
    split <;> assumption
  simp only [clampM,time_bind,leQ_time,leQ_val,time_charge,val_charge,clampCost,
    decide_eq_true_eq]
  exact Nat.add_le_add (arithmetic ho hu) (Nat.add_le_add le_rfl
    (Nat.add_le_add (arithmetic hl hv) le_rfl))

def decodeM (r : Frame) : TimeM Row := do
  let a ← castQ r.a
  let b ← castQ r.b
  let c ← castQ r.slack
  let x ← subQ a c
  let y ← addQ a c
  let l ← divQ x b
  let u ← divQ y b
  let w ← clampM l u
  TimeM.charge (r.left,r.right,w) 3

@[simp] theorem decodeM_val (s : ℕ) (r : Row) :
    (decodeM (frame s r)).val = shortRow s r := by
  simp only [decodeM,val_bind,castQ,val_charge,subQ_val,addQ_val,divQ_val,
    clampM_val,frame,shortRow,rounded]

def decodeCost (s : ℕ) :=
  let k := 2*s+14
  let a := scalar s
  k+(k+(k+(a+(a+(a+(a+(clampCost s+3)))))))

theorem decodeM_time {r : Row} (s : ℕ) (hw : 1/3 ≤ r.2.2 ∧ r.2.2 ≤ 3) :
    (decodeM (frame s r)).time ≤ decodeCost s := by
  let w := frame s r
  have ha : w.a.size ≤ s*2+12 := Nat.size_le.mpr (top_hi s hw)
  have hb : w.b.size ≤ s*2+10 := Nat.size_le.mpr (bottom_hi s r.2.2)
  have hc : w.slack.size ≤ 3 := by unfold w frame margin; dsimp; split <;> decide
  have ha' := sizeQ_natCast w.a
  have hb' := sizeQ_natCast w.b
  have hc' := sizeQ_natCast w.slack
  have hx := sizeQ_sub_le w.a w.slack
  have hy := sizeQ_add_le w.a w.slack
  have hl := sizeQ_div_le ((w.a:ℚ)-w.slack) w.b
  have hu := sizeQ_div_le ((w.a:ℚ)+w.slack) w.b
  change (decodeM w).time ≤ _
  simp only [decodeM,time_bind,castQ,time_charge,val_charge,sizeN,subQ_time,
    subQ_val,addQ_time,addQ_val,divQ_time,divQ_val,decodeCost]
  exact Nat.add_le_add (by omega) (Nat.add_le_add (by omega) (Nat.add_le_add (by omega)
    (Nat.add_le_add (arithmetic (by omega) (by omega))
    (Nat.add_le_add (arithmetic (by omega) (by omega))
    (Nat.add_le_add (arithmetic (by omega) (by omega))
    (Nat.add_le_add (arithmetic (by omega) (by omega))
    (Nat.add_le_add (clampM_time (by omega) (by omega)) le_rfl)))))))

def Regular (rows : List Row) := ∀ r ∈ rows, 1/3 ≤ r.2.2 ∧ r.2.2 ≤ 3

def decodeRowsCost (s : ℕ) := labels s*(decodeCost s+1)+1

theorem decoded {s : ℕ} {rows : List Row} (hw : Regular rows)
    (hn : rows.length ≤ labels s) :
    (mapL decodeM (rows.map (frame s))).val = rows.map (shortRow s) ∧
    (mapL decodeM (rows.map (frame s))).time ≤ decodeRowsCost s := by
  constructor
  · simp only [mapL_val,List.map_map,Function.comp_def,decodeM_val]
  · refine (map_time (u := decodeCost s) ?_).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by rw [List.length_map]; exact hn)) _)
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact decodeM_time _ (hw _ hr)

#print axioms decodeM_val
#print axioms decoded
end FPTASBoth.Ising.Explicit
