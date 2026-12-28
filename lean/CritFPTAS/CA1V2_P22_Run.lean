import CritFPTAS.CA1V2_P22_Trace

/-!
# CA-1 v2, P22. Complete lists of register instructions

Expand every term of every choice, independently of the initial bank.
The resulting lists retain the chronological order of the real and
patched dummy trials. A failed write or an overflow gives the empty
expression. Final projection is only applied at the end of the list.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi Trace D11
open D10 (Trial)
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d)

structure Event where
  trial : Trial
  site : x.V
  rate : ℂ
  length : ℕ
  writes : List (Write (Des L p x))
  term : Term L p x

variable {L p x}

def Event.move (a : Event L p x) (z : State L p x) :=
  shift L p x a.rate (trialKind a.trial) a.site a.length z ⟨a.writes,1⟩

def Event.prepend (a : Event L p x) (r : RPol) (t : Term L p x) : Term L p x :=
  { pol := AH.setE1 r * (AH.setE1 a.term.pol * t.pol)
    ids := a.term.ids ++ t.ids
    opens := a.term.opens ++ t.opens
    full := a.term.full ++ t.full
    neg := a.term.neg ++ t.neg }

def advance (a : Event L p x) (f : State L p x → Expr L p x) (z : State L p x) :
    Expr L p x :=
  match a.move z with
  | none => []
  | some (z',r) => (f z').map (a.prepend r)

def expand (b : Trial) (v : x.V) (α : ℂ) (q : ℕ) (s : Trace.Step L p x) :
    List (Event L p x) :=
  s.e.map fun t => ⟨b,v,α,q,s.writes,t⟩

theorem expand_branch (b : Trial) (v : x.V) (α : ℂ) (q : ℕ) (s : Trace.Step L p x)
    (f : State L p x → Expr L p x) (z : State L p x) :
    branch L p x α b v q z f s = (expand b v α q s).flatMap (fun a => advance a f z) := by
  simp only [branch,expand,List.flatMap_map,advance,Event.move]
  cases he : shift L p x α (trialKind b) v q z ⟨s.writes,1⟩ with
  | none => simp
  | some y =>
    obtain ⟨z',r⟩ := y
    simp only [times,pureTerm,specialize,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.flatMap_map,List.map_flatMap,Function.comp_def,List.map_map]
    rfl

variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Base L p x)

def offers (j : Fin x.t) (b : Trial) (v : x.V) (G : Label p x → Context x) :
    List (Event L p x) :=
  ⟨b,v,1,0,[],{pol := 1}⟩ ::
    (univ : Finset (Label p x)).toList.flatMap fun a =>
      (Trace.select Q L p x u (byKey x w ρ j) (G a) b (List.ofFn a.2)).flatMap
        (expand b v (p.B : ℂ)⁻¹ a.1.val)

/-- No row for a dummy trial away from the last departure. -/
def rows (j : Fin x.t) (b : Trial) : List (List (Event L p x)) :=
  match frame p x w j b with
  | none => []
  | some (v,G) => [offers Q L p x w ρ u j b v G]

def table (js : List (Fin x.t)) :=
  js.flatMap fun j => (List.finRange (4+4)).flatMap (rows Q L p x w ρ u j)

def schedules := D4.product (table Q L p x w ρ u (List.finRange x.t).reverse)

variable {L p x}
def sumRow (as : List (Event L p x)) (f : State L p x → Expr L p x)
    (z : State L p x) : Expr L p x := as.flatMap fun a => advance a f z

variable (L p x)

theorem options_eq (j : Fin x.t) (b : Trial) (f : State L p x → Expr L p x) :
    options Q L p x w ρ u j b f = (rows Q L p x w ρ u j b).foldr sumRow f := by
  funext z
  unfold options rows
  cases frame p x w j b with
  | none => rfl
  | some y =>
    obtain ⟨v,G⟩ := y
    simp only [List.foldr_cons,List.foldr_nil,sumRow,offers,List.flatMap_cons,
      List.flatMap_assoc,expand_branch,expand,pureTerm,List.map_cons,List.map_nil,
      List.flatMap_nil,List.append_nil]
    congr 1
    apply List.flatMap_congr
    intro a _
    apply List.flatMap_congr
    intro s _
    exact expand_branch _ _ _ _ _ _ _

theorem block_eq (j : Fin x.t) (bs : List Trial) (f : State L p x → Expr L p x) :
    bs.foldr (options Q L p x w ρ u j) f =
      (bs.flatMap (rows Q L p x w ρ u j)).foldr sumRow f := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldr_cons,options_eq,List.flatMap_cons,List.foldr_append,ih]

variable {L p x}

open Classical in
def finish (z : State L p x) : Expr L p x :=
  pureTerm (if z.2 = blank L p x then 1 else 0)

def run (es : List (Event L p x)) (z : State L p x) := es.foldr advance finish z

private theorem finish_eq (j : Fin x.t) (hj : j.val = 0) (z : State L p x) :
    pureTerm (terminal (project L p x j z)) = finish z := by
  classical
  simp only [terminal,finish,List.isEmpty_iff,project_empty L p x j hj]

variable (L p x)

private theorem paths_eq (js : List (Fin x.t)) (h : js ≠ [])
    (hz : ∀ j ∈ js, j.val = 0 → js.getLast? = some j)
    (hl : ∀ j, js.getLast? = some j → j.val = 0)
    (hn : js.Nodup) (z : State L p x) :
    paths Q L p x w ρ u js (encode L p x z) =
      (table Q L p x w ρ u js).foldr sumRow finish z := by
  classical
  induction js generalizing z with
  | nil => contradiction
  | cons j js ih =>
    change Trace.step Q L p x w ρ u j (paths Q L p x w ρ u js) _ = _
    rw [Trace.step,decode_encode]
    simp only [block_eq,table,List.flatMap_cons,List.foldr_append]
    suffices (fun y => paths Q L p x w ρ u js (project L p x j y)) =
        (table Q L p x w ρ u js).foldr sumRow finish by rw [this]; rfl
    funext y
    by_cases he : js = []
    · subst js
      exact finish_eq j (hl j rfl) y
    have hg : (j::js).getLast? = js.getLast? := by
      cases js with
      | nil => contradiction
      | cons => rfl
    have hj : j.val ≠ 0 := by
      intro hj
      have hm := hz j List.mem_cons_self hj
      rw [hg] at hm
      exact (List.nodup_cons.mp hn).1 (List.mem_of_getLast? hm)
    rw [project,if_neg (fun e => hj e.1)]
    exact ih he (fun k hk h₀ => hg ▸ hz k (List.mem_cons_of_mem _ hk) h₀)
      (fun k hk => hl k (hg.trans hk)) (List.nodup_cons.mp hn).2 y

variable {L p x}

theorem all_runs (rs : List (List (Event L p x))) (z : State L p x) :
    rs.foldr sumRow finish z = (D4.product rs).flatMap fun es => run es z := by
  induction rs generalizing z with
  | nil => simp [D4.product,run]
  | cons r rs ih =>
    rw [List.foldr_cons,sumRow,D4.product,List.flatMap_assoc]
    apply List.flatMap_congr
    intro a _
    simp only [run,List.flatMap_map,List.foldr_cons,advance]
    cases a.move z with
    | none => simp
    | some y =>
      obtain ⟨z',c⟩ := y
      dsimp only
      rw [ih,List.map_flatMap]
      rfl

variable (L p x)

/-- Exact expansion, before dropping zero terms or identifying equal histories. -/
theorem paths_runs (ht : 1 ≤ x.t) :
    paths Q L p x w ρ u (List.finRange x.t).reverse [] =
      (schedules Q L p x w ρ u).flatMap fun es => run es (D11.start L p x) := by
  classical
  have hlast : ∀ n, 1 ≤ n → ∀ k : Fin n, (List.finRange n).reverse.getLast? = some k ↔
      k.val = 0 := by
    intro n hn k
    cases n with
    | zero => omega
    | succ n =>
      rw [List.getLast?_reverse,List.finRange_succ,List.head?_cons,Option.some.injEq]
      exact ⟨fun he => he ▸ rfl, fun he => Fin.ext he.symm⟩
  have h0 : encode L p x (D11.start L p x) = [] := by simp [encode]
  have h := paths_eq Q L p x w ρ u (List.finRange x.t).reverse
    (by intro he; have := congrArg List.length he; simp at this; omega)
    (fun j _ => (hlast _ ht j).mpr) (fun j => (hlast _ ht j).mp)
    (List.nodup_reverse.mpr (List.nodup_finRange _)) (D11.start L p x)
  rw [h0,all_runs] at h
  exact h

end CritFPTAS.CA1V2J.P22.Run
end
