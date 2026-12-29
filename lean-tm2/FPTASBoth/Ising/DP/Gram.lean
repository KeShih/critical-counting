import FPTASBoth.Ising.DP.Prefixes
import FPTASBoth.Ising.DP.Compress
import FPTASBoth.Ising.AvoidPoly
import CriticalCounting.Walks.Cost.IsingParams

/-! A Gram entry is a sum over two signed lists. Both avoidance calls in a
summand use the same dart order, turn matrix and distinguished departure. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
open CriticalCounting.Walks.Ising.Lists CriticalCounting.Walks.Ising.Table
open CriticalCounting.Walks.Cost.IsingRun

namespace FPTASBoth.Ising.DP

def turns (Δ : ℕ) (s : Setup) : Greedy.Mat :=
  s.2.1.map fun a => s.2.1.map ((net Δ s.1.1).Q a)

def blockedMass (Δ : ℕ) (s : Setup) (h : ℕ) (B : List Port) : ℚ :=
  Avoid.frozen (turns Δ s) s.2.1 (s.2.1.map (headAt s.1.1))
    s.1.2.1 s.1.2.2.2 h B

def contribution (Δ : ℕ) (s : Setup) (h : ℕ) (a b : Record) : ℚ :=
  let B := a.2.2 ++ b.2.2
  if decide (a.1 = b.1) then
    sgnK a.2.1 * sgnK b.2.1 * (blockedMass Δ s h B -
      blockedMass Δ s h (headAt s.1.1 a.1 :: B))
  else 0

def inner (Δ : ℕ) (s : Setup) (h : ℕ) (u v : SList Dart) : ℚ :=
  ((records s.1.1 [] u).map fun a =>
    ((records s.1.1 [] v).map fun b => contribution Δ s h a b).sum).sum

def gramRows (Δ : ℕ) (s : Setup) (h : ℕ) (u : Mix Dart) : Greedy.Mat :=
  u.map fun p => u.map fun q => inner Δ s h p.2 q.2

def reduceMix (Δ : ℕ) (s : Setup) (h : ℕ) (u : Mix Dart) : Mix Dart :=
  selectRows u (gramRows Δ s h u) s.2.2.1

variable {Δ : ℕ} (hΔ : 3 ≤ Δ) (j : Job Δ)

theorem turns_eq :
    turns Δ (setup Δ j.val) = Avoid.matOf (actualNet j) (actualList j) := by
  rw [turns,setup_darts,Avoid.matOf]
  change (((actualList j).map packDart).map fun a =>
    ((actualList j).map packDart).map ((net Δ (runAt j.val.1 (key j))).Q a)) = _
  simp only [List.map_map,Function.comp_def,turn_eq,actualNet]

theorem blockedMass_eq (h : ℕ) {B : List Port} {H : Finset (ActualPort j)}
    (hh : covers j B H) : blockedMass Δ (setup Δ j.val) h B =
      avoidMassDP (actualNet j) (actualList j) (pivot hΔ j) (dep hΔ j) h H := by
  have hhead : ((actualList j).map packDart).map (headAt (setup Δ j.val).1.1) =
      (actualList j).map fun b => packPort ((actualNet j).head b) := by
    rw [List.map_map]
    exact List.map_congr_left fun b _ => head_eq j.val.1 (key j) b
  rw [blockedMass,turns_eq,setup_darts,hhead,request_eq hΔ j]
  exact Avoid.frozen_eq (actualNet j) (nodup_dartList _ _ _) mem_dartList
    (pivot hΔ j) (dep hΔ j) h (c := packDart) (fun _ _ e => packDart_eq.mp e) packPort hh

theorem inner_eq (h : ℕ) (u v : SList (Actual j)) :
    inner Δ (setup Δ j.val) h (packList u) (packList v) =
      gramDP (actualNet j) (actualList j) (pivot hΔ j) (dep hΔ j) h u v := by
  unfold inner gramDP
  refine records_sum j _ _ ?_ u (covers_nil j)
  intro a t ha
  refine records_sum j _ _ ?_ v (covers_nil j)
  intro b w hb
  have he : headAt (setup Δ j.val).1.1 (packDart t.1) =
      packPort ((actualNet j).head t.1) := head_eq j.val.1 (key j) t.1
  have hc := covers_union j ha.2.2 hb.2.2
  have hd := covers_push j hc ((actualNet j).head t.1)
  simp only [contribution,ha.1,hb.1,ha.2.1,hb.2.1,decide_eq_true_eq,packDart_eq,
    he,blockedMass_eq hΔ j h hc,blockedMass_eq hΔ j h hd]

theorem reduceMix_eq (h : ℕ) (u : Mix (Actual j)) :
    reduceMix Δ (setup Δ j.val) h (packMix u) =
      packMix (compress (actualNet j) (actualList j) (pivot hΔ j)
        (dep hΔ j) h (countM Δ j.val.1) u) := by
  have hg : gramRows Δ (setup Δ j.val) h (packMix u) =
      u.map fun p => u.map fun q =>
        gramDP (actualNet j) (actualList j) (pivot hΔ j) (dep hΔ j) h p.2 q.2 := by
    simp only [gramRows,packMix,List.map_map,Function.comp_def,inner_eq hΔ j]
  rw [reduceMix,hg]
  exact selectRows_eq _ _ _ _ _ _ _

#print axioms reduceMix_eq
end FPTASBoth.Ising.DP
