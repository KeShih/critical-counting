import FPTASBoth.HardProblemPorts
import FPTASBoth.BitLength
import FPTASBoth.Loop

/-! Uniform reachability for the canonical dart list and the exact contact
ball. Every intermediate list is duplicate-free. Its encoding has a cubic
bound independent of the number of rounds. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem)
open CritFPTAS.KEnum (dartStep dartsIter dartsQ)
open CritFPTAS.ContactAsm (ballStep ballIter ballL)
namespace FPTASBoth.HardInput.Problem

section Spec
variable {d n : ℕ} (P : DirectedProblem (Fin n) d)

def reach (rev : Bool) (x : Context n) (i : ℕ) : List (Context n) :=
  (fun l => if rev then ballStep P l else dartStep P l)^[i] [x]

theorem reach_succ (rev : Bool) (x : Context n) (i : ℕ) :
    reach P rev x (i+1) =
      if rev then ballStep P (reach P rev x i) else dartStep P (reach P rev x i) := by
  unfold reach
  rw [Function.iterate_succ_apply']

theorem reach_darts (i : ℕ) : reach P false (none,P.root) i = dartsQ P i := by
  unfold dartsQ
  induction i with
  | zero => rfl
  | succ i ih => rw [reach_succ,ih,dartsIter] <;> rfl

theorem reach_ball (x : Context n) (i : ℕ) : reach P true x i = ballIter P i [x] := by
  have aux (l : List (Context n)) : (ballStep P)^[i] l = ballIter P i l := by
    induction i generalizing l with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply,ballIter,ih]
  exact aux [x]

theorem reach_nodup (rev : Bool) (x : Context n) (i : ℕ) : (reach P rev x i).Nodup := by
  cases i with
  | zero => exact List.nodup_singleton _
  | succ i =>
    rw [reach_succ]
    split <;> exact List.nodup_dedup _

def capacity (n : ℕ) := ((n + 1) * n) * (2 * (3 * n + 7) + 1)

theorem dart_length (x : Context n) : (encDart (dart x)).length ≤ 3 * n + 7 := by
  rcases x with ⟨_ | p,v⟩
  · simp only [encDart,encFlag,dart,flag,length_encProd,encBool_apply,List.length_singleton,
      encUnary_apply,List.length_replicate]
    omega
  · simp only [encDart,encFlag,dart,flag,length_encProd,encBool_apply,List.length_singleton,
      encUnary_apply,List.length_replicate]
    omega

theorem reach_length (rev : Bool) (x : Context n) (i : ℕ) :
    (encDarts ((reach P rev x i).map dart)).length ≤ capacity n := by
  refine BitLength.framed encDart (n := (n+1)*n) (b := 3*n+7) ?_ ?_
  · simpa only [List.length_map, Context, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      using (reach_nodup P rev x i).length_le_card
  · intro y h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact dart_length z

theorem capacity_bound {A : Type} {s f : A → ℕ} (h : PolyBounded s f) :
    PolyBounded s (fun a => capacity (f a)) :=
  ((h.add (.const 1)).mul h).mul
    (((PolyBounded.const 2).mul (((PolyBounded.const 3).mul h).add (.const 7))).add (.const 1))

def finishBall (r : Raw) (x : Dart) (l : List Dart) : List ℕ :=
  if member r x.2 then (l.map Prod.snd).dedup else [x.2]

theorem finishBall_eq (x : Context n) (i : ℕ) :
    finishBall (pack P) (dart x) ((reach P true x i).map dart) =
      (ballL P i x.1 x.2).map Fin.val := by
  rcases x with ⟨p,v⟩
  rw [finishBall,reach_ball,ballL]
  by_cases h : v ∈ P.S
  · rw [if_pos h, ← List.dedup_map_of_injective Fin.val_injective, List.map_map, List.map_map]
    simp only [dart,member_eq,h,decide_true,↓reduceIte,Function.comp_def] <;> rfl
  · simp [dart,member_eq,h]

end Spec

theorem finishBallPoly {A : Type} {e : A ↪ List Bool} {r : A → Raw} {x : A → Dart}
    {l : A → List Dart} (hr : ComputableInPolyTime r e encRaw)
    (hx : ComputableInPolyTime x e encDart) (hl : ComputableInPolyTime l e encDarts) :
    ComputableInPolyTime (fun a => finishBall (r a) (x a) (l a)) e encVertices :=
  ComputableInPolyTime.ite (memberPoly hr hx.snd')
    (ComputableInPolyTime.dedup
      ((ComputableInPolyTime.map (ComputableInPolyTime.snd encFlag encUnary)).comp hl))
    (cons' hx.snd' (const []))

section Reads
variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A} {n : E → ℕ} {d : ℕ}
    {P : ∀ a, DirectedProblem (Fin (n a)) d} {x : ∀ a, Context (n a)} {k : E → ℕ}

theorem readReach (rev : Bool) (hr : Realize e ρ encRaw (fun a => pack (P a)))
    (hx : Realize e ρ encDart (fun a => dart (x a))) (hk : Realize e ρ encUnary k) :
    Realize e ρ encDarts (fun a => (reach (P a) rev (x a) (k a)).map dart) := by
  obtain ⟨g,hg,he⟩ := hr
  obtain ⟨u,hu,hu'⟩ := hx
  have hn : PolyBounded (fun a => (e a).length) (fun a => size (g a)) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_def] using
      (sizePoly.comp hg).polyBounded_length
  obtain ⟨Q,hQ⟩ := (capacity_bound hn).exists_polynomial
  let state (a : E) (i : ℕ) := (reach (P a) rev (x a) i).map dart
  refine Realize.trace (state := state) hk ?_ ?_ Q ?_
  · refine ⟨_,cons' hu (const []),fun a => ?_⟩
    change [u (ρ a)] = [dart (x a)]
    rw [hu']
  · refine ⟨_,stepPoly rev (hg.comp (ComputableInPolyTime.fst e encDarts))
      (ComputableInPolyTime.snd e encDarts),?_⟩
    rintro ⟨⟨a,i⟩,_⟩
    change step rev (g (ρ a)) ((reach (P a) rev (x a) i).map dart) =
      (reach (P a) rev (x a) (i+1)).map dart
    rw [he,step_eq,reach_succ]
  · intro a i _
    have h : capacity (size (g (ρ a))) ≤ Q.eval (e (ρ a)).length := hQ (ρ a)
    rw [he,size_eq] at h
    exact (reach_length (P a) rev (x a) i).trans h

theorem readDarts (hr : Realize e ρ encRaw (fun a => pack (P a)))
    (hk : Realize e ρ encUnary k) :
    Realize e ρ encDarts (fun a => (dartsQ (P a) (k a)).map dart) := by
  have hx : Realize e ρ encDart (fun a => dart (none,(P a).root)) :=
    (Realize.const ρ e encFlag (false,0)).pair (readRoot hr)
  simpa only [reach_darts] using readReach (x := fun a => (none,(P a).root)) false hr hx hk

theorem readBall (hr : Realize e ρ encRaw (fun a => pack (P a)))
    (hx : Realize e ρ encDart (fun a => dart (x a))) (hk : Realize e ρ encUnary k) :
    Realize e ρ encVertices (fun a => (ballL (P a) (k a) (x a).1 (x a).2).map Fin.val) := by
  obtain ⟨l,hl,hl'⟩ := readReach (x := x) true hr hx hk
  obtain ⟨r,hr,hr'⟩ := hr
  obtain ⟨w,hw,hw'⟩ := hx
  refine ⟨_,finishBallPoly hr hw hl,fun a => ?_⟩
  change finishBall (r (ρ a)) (w (ρ a)) (l (ρ a)) = _
  rw [hr',hw',hl',finishBall_eq]

theorem readPorts (hr : Realize e ρ encRaw (fun a => pack (P a)))
    (hx : Realize e ρ encDart (fun a => dart (x a))) :
    Realize e ρ encVertices (fun a => (CritFPTAS.MSATab.portsC
      (P a) (x a).1 (x a).2).map Fin.val) := by
  obtain ⟨r,hr,hr'⟩ := hr
  obtain ⟨w,hw,hw'⟩ := hx
  refine ⟨_,portsPoly hr hw,fun a => ?_⟩
  change ports (r (ρ a)) (w (ρ a)) = _
  rw [hr',hw',ports_eq]

end Reads
#print axioms reach_length
#print axioms readPorts
#print axioms readReach
#print axioms readDarts
#print axioms readBall
end FPTASBoth.HardInput.Problem
