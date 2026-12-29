import FPTASBoth.HardLocalReport
import FPTASBoth.HardMerge
import FPTASBoth.GreedyBoth
import FPTASBoth.Amounts
import CritFPTAS.engaFinal

/-! Uniform raw data for the finite walk with two visit counters and a tracker.
None is distinct both from a dart without a predecessor and from any vertex. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN
open CriticalCounting.Walks.HardCore.Sample (groupK)
namespace FPTASBoth.HardInput.CIT

abbrev Opt := Option ℕ
abbrev Dart := Option (Opt × ℕ)
abbrev State := Dart × ℕ × ℕ × ℕ
abbrev Visits := List (ℕ × Keys.Move)
abbrev Spec := ℕ × Visits × Visits × List Keys.Reading × Opt
abbrev Model := Problem.Raw × Spec × ℕ
abbrev Arc := State × Opt × List ℕ × ℚ
abbrev Choice := List ℕ × ℚ × ℚ
abbrev Record := State × Choice
abbrev encOpt := encSilentOption encUnary
abbrev encDart := encSilentOption (encProd encOpt encUnary)
abbrev encState := encProd encDart (encProd encUnary (encProd encUnary encUnary))
abbrev encVisits := encList (encProd encUnary Keys.encMove)
abbrev encSpec := encProd encUnary (encProd encVisits
  (encProd encVisits (encProd (encList Keys.encReading) encOpt)))
abbrev encModel := encProd Problem.encRaw (encProd encSpec encUnary)
abbrev encArc := encProd encState (encProd encOpt (encProd (encList encUnary) encRat))
abbrev encChoice := encProd (encList encUnary) (encProd encRat encRat)
abbrev encRecord := encProd encState encChoice

variable {n d J K : ℕ}

def dart (a : WSt (Fin n)) : Dart := a.toDart.map fun p => (p.1.map Fin.val,p.2.val)
def state (a : CSt (Fin n) J K) : State := (dart a.1,a.2.1.val,a.2.2.1.val,a.2.2.2.val)
def visits (l : List (Fin n × MoveType (Fin n) d)) : Visits :=
  l.map fun p => (p.1.val,Keys.packMove p.2)
def spec (c : CSpec (Fin n) d) : Spec :=
  (c.J,visits c.Da,visits c.Db,c.req.map Keys.packReading,c.xa.map Fin.val)
def model (P : DirectedProblem (Fin n) d) (c : CSpec (Fin n) d) (k : ℕ) : Model :=
  (Problem.pack P,spec c,k)
def arc (a : CSt (Fin n) J K × Option (Fin n) × List (Fin n) × ℚ) : Arc :=
  (state a.1,a.2.1.map Fin.val,a.2.2.1.map Fin.val,a.2.2.2)
def choice (a : EngA.Cand (Fin n)) : Choice := (a.E.map Fin.val,a.w,a.m)
def record (a : EngA.Rec (CSt (Fin n) J K) (Fin n)) : Record :=
  (state a.u,a.E.map Fin.val,a.w,a.m)

private theorem opt_inj {A B : Type} {f : A → B} (hf : Function.Injective f) :
    Function.Injective (Option.map f) := by
  intro a b h
  cases a <;> cases b <;> simpa [hf.eq_iff] using h

theorem dart_injective : Function.Injective (dart (n := n)) := by
  intro a b h
  cases a <;> cases b <;> simp [dart,WSt.toDart] at h ⊢
  obtain ⟨hp,hq⟩ := h
  exact ⟨opt_inj Fin.val_injective hp,Fin.ext hq⟩

theorem state_injective : Function.Injective (state (n := n) (J := J) (K := K)) := by
  rintro ⟨u,a,b,i⟩ ⟨v,a',b',i'⟩ h
  simp only [state,Prod.mk.injEq] at h
  exact Prod.ext (dart_injective h.1)
    (Prod.ext (Fin.ext h.2.1) (Prod.ext (Fin.ext h.2.2.1) (Fin.ext h.2.2.2)))

theorem group_map {U V X Y : Type} [DecidableEq U] [DecidableEq V]
    {f : U → V} (hf : Function.Injective f) (g : X → Y) (l : List (U × X)) :
    groupK (l.map fun p => (f p.1,g p.2)) =
      (groupK l).map fun z => (f z.1,z.2.map g) := by
  have h : (l.map fun p => (f p.1,g p.2)).map Prod.fst = (l.map Prod.fst).map f := by
    simp only [List.map_map] <;> rfl
  rw [groupK,h,List.dedup_map_of_injective hf,groupK]
  simp only [List.map_map,List.filter_map,Function.comp_def,hf.eq_iff]

theorem group_poly {X V Y : Type} [DecidableEq V] {e : X ↪ List Bool}
    {v : V ↪ List Bool} {y : Y ↪ List Bool} {l : X → List (V × Y)}
    (hl : ComputableInPolyTime l e (encList (encProd v y))) :
    ComputableInPolyTime (fun x => groupK (l x)) e (encList (encProd v (encList y))) := by
  have hkeys := dedup ((ComputableInPolyTime.map (ComputableInPolyTime.fst v y)).comp hl)
  have hx := ComputableInPolyTime.fst e v
  have hk := ComputableInPolyTime.snd e v
  have hitems := filterWith (decide_eq' (ComputableInPolyTime.snd v (encProd v y)).fst'
    (ComputableInPolyTime.fst v (encProd v y))) hk (hl.comp hx)
  exact mapWithInput (f := fun x k => (k,((l x).filter fun p => decide (p.1=k)).map Prod.snd))
    hkeys (hk.prod ((ComputableInPolyTime.map (ComputableInPolyTime.snd v y)).comp hitems))

end FPTASBoth.HardInput.CIT
