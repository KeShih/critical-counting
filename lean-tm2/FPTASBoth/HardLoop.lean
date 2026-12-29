import FPTASBoth.HardEvaluate

/-! Size-checked iteration of the hard-core algorithm on directed queries.
The step program is given the original query and the current representation.
The counter is used by the loop alone. -/
open CritFPTAS CritFPTAS.MSA
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace FPTASBoth.HardInput.Store

variable {d : ℕ} (K : MSAConsts d)

def count (a : Visit d) : ℕ := K.c.steps d a.x.n (epsN a.x.m)
def layers (a : Visit d) (i : ℕ) : LPair (Fin a.x.n) d a.x.n :=
  MSARun.itR K (Fin a.x.n) (problem a) a.x.n (epsN a.x.m) i
def tape (a : Visit d) (i : ℕ) := state (layers K a i)

theorem tape_bound (hk : BoundsK MSATab.tabQ K) :
    ∃ P : Polynomial ℕ, ∀ (a : Visit d) (i : ℕ),
      (encState (tape K a i)).length ≤ P.eval (encQuery (address a)).length := by
  obtain ⟨D,hD⟩ := MSARun.runE_bounds K hk
  let s := fun a : Query => (encQuery a).length
  have hn : PolyBounded s (fun a => a.1.1.1) := by
    simpa only [s,encUnary_apply,List.length_replicate] using Params.nPoly.polyBounded_length
  have hb : PolyBounded s (Params.fromQuery (fun n m => (n + m + 2) ^ D)) := by
    simpa only [s,encUnary_apply,List.length_replicate] using
      (Params.budgetPoly D).polyBounded_length
  obtain ⟨P,hP⟩ := (stateCap_poly ((hn.add (.const (Keys.trials d))).add hb)).exists_polynomial
  refine ⟨P,fun a i => ?_⟩
  let b := a.x.n + Keys.trials d + (a.x.n + a.x.m + 2)^D
  have hv := hD (Fin a.x.n) (problem a) a.x.m a.precision
  rw [Fintype.card_fin] at hv
  have hs : (layers K a i).1.size + (layers K a i).2.size ≤ (a.x.n + a.x.m + 2)^D :=
    (hv.2 i).1
  have hu : a.x.n ≤ b := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have ht : Keys.trials d ≤ b := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  exact (state_length hu ht (layers K a i) (hs.trans (Nat.le_add_left _ _))
    (Keys.iter_keys K (Fin a.x.n) (problem a) a.x.n (epsN a.x.m) i)).trans (hP (address a))

theorem start_realize : Realize encQuery address encState (fun a : Visit d => tape K a 0) :=
  ⟨_,start_poly.comp Params.nPoly,fun a => start_eq a.x.n d⟩

abbrev Turn := {z : Visit d × ℕ // z.2 < count K z.1}
abbrev encTurn := encProd encQuery encState

def current (z : Turn K) := (address z.val.1,tape K z.val.1 z.val.2)
def nextTape (z : Turn K) := tape K z.val.1 (z.val.2 + 1)

theorem final_tape (hk : BoundsK MSATab.tabQ K)
    (hf : Realize encTurn (current K) encState (nextTape K)) :
    Realize encQuery address encState (fun a : Visit d => tape K a (count K a)) := by
  obtain ⟨P,hP⟩ := tape_bound K hk
  exact Realize.trace (state := tape K) (Params.stepsUnary K hk) (start_realize K) hf P
    (fun a i _ => hP a i)

theorem estimate_of_turn (hk : BoundsK MSATab.tabQ K)
    (hf : Realize encTurn (current K) encState (nextTape K)) :
    Realize encQuery address encRat (estimate K) := by
  obtain ⟨u,hu,he⟩ := Params.argsUnary K hk
  obtain ⟨p,hp,hp'⟩ := final_tape K hk hf
  refine ⟨_,rat_mul' hu.snd'.fst' (root_poly.comp hp.snd'),?_⟩
  intro a
  change (u (address a)).2.1 * root (p (address a)).2 = _
  rw [he,hp']
  change K.c.R d a.x.n (epsN a.x.m) * root (levels (layers K a (count K a)).2) = _
  rw [root_eq]
  rfl

#print axioms tape_bound
#print axioms estimate_of_turn
end FPTASBoth.HardInput.Store
