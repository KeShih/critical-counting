import FPTASBoth.HardOuter
import FPTASBoth.Realize
import CritFPTAS.MilestoneARun
import CritFPTAS.MSAN_degOK_iff
import CritFPTAS.MilestoneA

/-! Reduce the complete hard-core machine to the rational-valued run on one directed
problem. Neither a representation of a power set nor a vertex-dependent machine is used. -/

open CritFPTAS CritFPTAS.MSA CritFPTAS.MSA.FPTASInputQ CritFPTAS.MilestoneAAsm
open Turing.MultiTapeTM

namespace FPTASBoth.HardInput

structure Visit (d : ℕ) where
  x : FPTASInput
  valid : DegOK d x
  precision : 1 ≤ x.m
  u : Fin x.n
  v : Fin x.n
  edge : x.graph.Adj u v
  forward : u < v

variable {d : ℕ}

def address (a : Visit d) : Query := ((data a.x, a.u.val), a.v.val)

def problem (a : Visit d) : DirectedProblem (Fin a.x.n) d :=
  DirectedProblem.ofLists a.x.graph (nblOf a.x) (nblOf_mem a.x) (nblOf_nodup a.x)
    a.valid (alive a.x a.u a.v) a.v ((alive_self a.x a.u a.v).mpr a.forward)
    (alive_degree a.x ((MSA.N.degOK_iff _ _).mpr a.valid) _ _ a.edge)

def estimate (K : MSAConsts d) (a : Visit d) : ℚ :=
  repZhatE MSATab.tabQ K (Fin a.x.n) (problem a) a.x.n (epsN a.x.m)

theorem estimate_eq (K : MSAConsts d) (a : Visit d) :
    estimate K a =
      zhatFamE MSATab.tabQ K a.x.graph (nblOf a.x) (nblOf_mem a.x) (nblOf_nodup a.x)
        a.valid (epsRound (1 / (a.x.m : ℚ))) (alive a.x a.u a.v) a.v := by
  have he : epsRound (1 / (a.x.m : ℚ)) = epsN a.x.m := by simp [epsRound,epsN]
  have hh := And.intro ((alive_self a.x a.u a.v).mpr a.forward)
    (alive_degree a.x ((MSA.N.degOK_iff _ _).mpr a.valid) a.u a.v a.edge)
  delta zhatFamE
  rw [dite_eq_left hh, he, Fintype.card_fin] <;> rfl

theorem core_of_query (K : MSAConsts d)
    (h : Realize encQuery address encRat (estimate K)) :
    Realize encData (fun x : {x : FPTASInput // good d (data x) = true} => data x.val)
      encRat (fun x => coreOf MSATab.tabQ K x.val) := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨outer p (lamcQ d), outerPoly hp _, ?_⟩
  rintro ⟨x,hx⟩
  have hv : DegOK d x ∧ 1 ≤ x.m := (good_iff d x).mp hx
  change outer p (lamcQ d) (data x) = coreOf MSATab.tabQ K x
  rw [coreOf, dite_eq_left hv]
  delta fptasEstE
  refine outer_eq x _ _ _ ?_
  intro u v ha hu
  let a : Visit d := ⟨x,hv.1,hv.2,u,v,ha,hu⟩
  exact (he a).trans (estimate_eq K a)

def execution (K : MSAConsts d) (a : Visit d) :=
  MSARun.zhatRunM K (Fin a.x.n) (problem a) (List.finRange a.x.n)
    (fun _ => List.mem_finRange _) (Fintype.card (Fin a.x.n)) (problem a).S.card (epsN a.x.m)

theorem execution_val (K : MSAConsts d) (a : Visit d) : (execution K a).val = estimate K a := by
  rw [execution, MSARun.zhatRunM_val u_citNM_val u_tabLawM_val _ _ _ _ _ _ _ _ rfl rfl,
    Fintype.card_fin]
  rfl

theorem execution_bounds (K : MSAConsts d) (hk : BoundsK MSATab.tabQ K) :
    ∃ C : ℕ, ∀ a : Visit d,
      (execution K a).time ≤ (a.x.n + a.x.m + 2) ^ C ∧
      CriticalCounting.Ising.Cost.sizeQ (execution K a).val ≤ (a.x.n + a.x.m + 2) ^ C := by
  obtain ⟨C,h⟩ := MSARun.zhatRunM_time u_citNM_val u_citNM_time u_tabLawM_val
    u_tabRowM_time u_tabLawM_time u_tabEnum_length K hk
  refine ⟨C,fun a => ?_⟩
  have q := h (Fin a.x.n) (problem a) (List.finRange a.x.n) (fun _ => List.mem_finRange _)
    a.x.m a.precision (by simp)
  change (execution K a).time ≤ (Fintype.card (Fin a.x.n) + a.x.m + 2) ^ C ∧
    CriticalCounting.Ising.Cost.sizeQ (execution K a).val ≤
      (Fintype.card (Fin a.x.n) + a.x.m + 2) ^ C at q
  rwa [Fintype.card_fin] at q

#print axioms execution_bounds
#print axioms execution_val
end FPTASBoth.HardInput

