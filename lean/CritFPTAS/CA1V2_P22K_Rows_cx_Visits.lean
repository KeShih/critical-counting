import CritFPTAS.CA1V2_P22K_Rows_cx_Order

/-! Contraction of a schedule using only flags and single late witnesses. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe atSite)
open D10 (Trial Code)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
variable {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {R : List (Run.Event L p x)} {T : D11.Signs L p x} {j : Des L p x}
  {n : ℕ} {b : Trial} {z : Atom L p x} {zs : List (Atom L p x)}

variable {es : List (Run.Event L p x)}

def stamp (w : Word d x.t) (a : Run.Event L p x) : Slot :=
  some (trialKind a.trial,atSite x w a.site)

def booked (w : Word d x.t) (n : ℕ) (j : Des L p x) : Slot :=
  if n ≤ atSite x w j.1 then some (.f13,atSite x w j.1) else some (.r14,n)

def flagsAt (w : Word d x.t) (n : ℕ) (P : Finset (Des L p x)) (j : Des L p x) :=
  decide (j ∈ P ∧ n ≤ atSite x w j.1)

def instruction (w : Word d x.t) (n : ℕ) (P : Finset (Des L p x))
    (j : Des L p x) (s : Slot) : List (Write (Des L p x)) :=
  if j ∈ P ∧ s = booked w n j then
    [if n ≤ atSite x w j.1 then .early j .empty .flag else .late j false false]
  else []

def Script (w : Word d x.t) (n : ℕ) (P : Finset (Des L p x)) (a : Run.Event L p x) : Prop :=
  (∀ j, (loc j a).ws = instruction w n P j (stamp w a)) ∧
  (∀ j ∈ a.term.opens, j ∈ P ∧ stamp w a = some (.r14,n)) ∧ a.term.opens.Nodup

def Timed (w : Word d x.t) (es : List (Run.Event L p x)) :=
  es.map (stamp w) = (List.range' 0 (x.t+1)).flatMap quartet

theorem Timed.unique (he : Timed w es) : (es.map (stamp w)).Nodup := by
  rw [he]
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    simp [quartet]
  · apply (List.nodup_range' (s := 0) (n := x.t+1)).imp
    intro a b h s hs hs'
    simp [quartet] at hs hs'
    rcases hs with rfl|rfl|rfl|rfl <;> simp_all

theorem Timed.contains (he : Timed w es) (hn : n ≤ x.t) (k : ReqKind) :
    some (k,n) ∈ es.map (stamp w) := by
  rw [he]
  refine List.mem_flatMap.mpr ⟨n,List.mem_range'_1.mpr (by omega),?_⟩
  cases k <;> simp [quartet]

private theorem run_quiet (j : Des L p x) (a : Run.Event L p x) (es : List (Run.Event L p x))
    (h : (loc j a).ws = [] ∨ (loc j a).ws = [.early j .empty .empty] ∨
      (loc j a).ws = [.late j false false]) :
    Run.contract j (a::es) (.empty,false) = Run.contract j es (.empty,false) := by
  rw [Run.contract,effect_loc,factor_loc,Loc.effect,Loc.before,Loc.factor]
  rcases h with h|h|h <;> rw [h] <;>
    cases (loc j a).kind <;> simp [D11.freeze,Run.change]

theorem quiet (j : Des L p x) (h : ∀ a ∈ es, (loc j a).ws = [] ∨
    (loc j a).ws = [.early j .empty .empty] ∨ (loc j a).ws = [.late j false false]) :
    Run.contract j es (.empty,false) = 1 := by
  induction es with
  | nil => simp [Run.contract]
  | cons a es ih =>
    rw [run_quiet j a es (h a List.mem_cons_self)]
    exact ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))

/-- Only the flag and its consumer appear in this projection. -/
def flagWord (j : Des L p x) (c t : ℕ) (s : Slot) : List (Write (Des L p x)) :=
  if s = some (.f13,c) then [.early j .empty .flag]
  else if s = some (.rcd,t) then [.early j .flag .empty]
  else []

private theorem flag_word (j : Des L p x) (c t N : ℕ) (hc : c ≤ t) (ht : t < N) :
    ((List.range' 0 N).flatMap quartet).flatMap (flagWord j c t) =
      [.early j .empty .flag,.early j .flag .empty] := by
  have skip (i k : ℕ) (h : ∀ y, i ≤ y → y < i+k → y ≠ c ∧ y ≠ t) :
      ((List.range' i k).flatMap quartet).flatMap (flagWord j c t) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro s hs
    obtain ⟨y,hy,hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨h₁,h₂⟩ := List.mem_range'_1.mp hy
    obtain ⟨hn,hnt⟩ := h y h₁ h₂
    simp [quartet] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> simp [flagWord,hn,hnt]
  rw [show N = c + (N-c) by omega,← List.range'_append_1,Nat.zero_add,List.flatMap_append,
    List.flatMap_append,skip _ _ (by intros; omega),List.nil_append,
    show N-c = (N-c-1)+1 by omega,List.range'_succ,List.flatMap_cons,List.flatMap_append]
  rcases hc.eq_or_lt with rfl|h
  · rw [skip _ _ (by intros; omega)]
    simp [quartet,flagWord]
  · rw [show N-c-1 = (t-(c+1)) + (N-t) by omega,← List.range'_append_1,
      show c+1+(t-(c+1)) = t by omega,List.flatMap_append,List.flatMap_append,
      skip _ _ (by intros; omega),List.nil_append,show N-t = (N-t-1)+1 by omega,
      List.range'_succ,List.flatMap_cons,List.flatMap_append,skip _ _ (by intros; omega)]
    simp [quartet,flagWord,h.ne,h.ne']

private theorem run_flag (j : Des L p x) (e : Early) (he : e = .empty ∨ e = .flag)
    (ws : List (Write (Des L p x))) (es : List (Run.Event L p x))
    (hl : es.flatMap (fun y => (loc j y).ws) = ws)
    (hf : ws.foldlM (Run.change j) (e,false) = some (.empty,false))
    (hh : ∀ y ∈ ws, y = .early j .empty .flag ∨ y = .early j .flag .empty) :
    Run.contract j es (e,false) = 1 := by
  subst ws
  induction es generalizing e with
  | nil =>
    simp at hf
    simp [Run.contract,hf]
  | cons a es ih =>
    have hs : (loc j a).before j (e,false) = (e,false) := by
      rcases he with rfl|rfl <;> simp [Loc.before,D11.freeze]
    have ht : (loc j a).factor j (e,false) = 1 := by
      rcases he with rfl|rfl <;> cases he : (loc j a).kind <;> simp [Loc.factor,he]
    rw [Run.contract,effect_loc,factor_loc,ht,Loc.effect,hs]
    rw [List.flatMap_cons,List.foldlM_append] at hf
    rw [List.flatMap_cons] at hh
    have step (l : List (Write (Des L p x))) (hl : ∀ y ∈ l,
        y = .early j .empty .flag ∨ y = .early j .flag .empty)
        (g : Early) (hg : g = .empty ∨ g = .flag) :
        ∀ u, l.foldlM (Run.change j) (g,false) = some u →
          u = (.empty,false) ∨ u = (.flag,false) := by
      clear hf
      induction l generalizing g with
      | nil =>
        intro u hu
        cases hu
        exact hg.imp (congrArg (·,false)) (congrArg (·,false))
      | cons z l il =>
        specialize il (fun _ h => hl _ (List.mem_cons_of_mem _ h))
        have := hl z List.mem_cons_self
        intro u hu
        rcases this with rfl|rfl <;> rcases hg with rfl|rfl <;>
          simp [Run.change] at hu <;>
          first | exact il .flag (Or.inr rfl) u hu | exact il .empty (Or.inl rfl) u hu
    cases hu : (loc j a).ws.foldlM (Run.change j) (e,false) with
    | none => simp [hu] at hf
    | some u =>
      rcases step _ (fun _ hm => hh _ (List.mem_append_left _ hm)) _ he u hu with rfl|rfl <;>
        simp only [one_mul] <;> refine ih _ (by simp) ?_ (fun _ hm => hh _ (List.mem_append_right _ hm)) <;>
        simpa [hu] using hf

theorem flagged (he : Timed w es) (j : Des L p x) {c t : ℕ} (hc : c ≤ t) (ht : t ≤ x.t)
    (hwrites : ∀ a ∈ es, (loc j a).ws = flagWord j c t (stamp w a)) :
    Run.contract j es (.empty,false) = 1 := by
  refine run_flag j _ (Or.inl rfl) [.early j .empty .flag,.early j .flag .empty] es ?_
    (by simp [Run.change]) (by simp)
  rw [← flag_word j c t (x.t+1) hc (by omega),← he,List.flatMap_map]
  exact List.flatMap_congr hwrites

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
