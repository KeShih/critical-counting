import FPTASBoth.Ising.DP.Mixture

/-! Connect the raw insertion input, stored levels, and marked-table target.
The unbounded mathematical function tblF serves as a specification. A machine
sees only the explicit setup data and materialized levels. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final
open CriticalCounting.Walks.Ising.Lists CriticalCounting.Walks.Ising.Table

namespace FPTASBoth.Ising.DP

/-- ((rows with insertion number, (x, arrival, departure)), darts, M, J, N). -/
abbrev Setup := (Run × Request) × List Dart × ℕ × ℕ × ℕ
abbrev encSetup : Setup ↪ List Bool := encProd (encProd encRun encRequest)
  (encProd (encList encDart) (encProd encUnary (encProd encUnary encUnary)))

def request (r : Run) : Request :=
  let u := owner r.1 true r.2
  ((u,0), ((false,0,r.2),false), ((true,u,0),true))

def setup (Δ : ℕ) (p : Query Δ) : Setup :=
  let r := (p.1.val.2.1, p.2)
  ((r, request r), darts p.1.val.1 p.1.val.2.1.length Δ, countM Δ p.1, countJ Δ p.1, p.1.val.1 * Δ)

theorem request_poly : ComputableInPolyTime request encRun encRequest := by
  have hl := ComputableInPolyTime.fst (encList encRow) encUnary
  have hk := ComputableInPolyTime.snd (encList encRow) encUnary
  have hu := owner_poly hl (ComputableInPolyTime.const true) hk
  have hx : ComputableInPolyTime (fun r : Run => (owner r.1 true r.2,0)) encRun encPort :=
    hu.prod (ComputableInPolyTime.const 0)
  have ha : ComputableInPolyTime (fun r : Run => ((false,0,r.2),false)) encRun encDart :=
    ((ComputableInPolyTime.const false).prod ((ComputableInPolyTime.const 0).prod hk)).prod
      (ComputableInPolyTime.const false)
  exact hx.prod (ha.prod (((ComputableInPolyTime.const true).prod hx).prod
    (ComputableInPolyTime.const true)))

theorem setup_poly (Δ : ℕ) : ComputableInPolyTime (setup Δ) (encQuery Δ) encSetup := by
  have hx := ComputableInPolyTime.fst (encChecked Δ) encUnary
  have hp := (checked_val_poly Δ).comp hx
  have hn := vertex_poly.comp hp
  have hl := rows_poly.comp hp
  have hr := hl.prod (ComputableInPolyTime.snd (encChecked Δ) encUnary)
  have hd := darts_poly Δ hn (length_list' hl)
  have hc := unary_mul' hn (ComputableInPolyTime.const Δ)
  exact (hr.prod (request_poly.comp hr)).prod
    (hd.prod (((countM_poly Δ).comp hx).prod (((countJ_poly Δ).comp hx).prod hc)))

def start (Δ : ℕ) (s : Setup) : Level := initialLevel Δ s.1.1 s.2.1

def finish (Δ : ℕ) (s : Setup) (t : Level) : MarkedMix := markLevel Δ s.1.1 s.1.2 t

theorem start_poly (Δ : ℕ) : ComputableInPolyTime (start Δ) encSetup encLevel := by
  have hs : ComputableInPolyTime id encSetup encSetup := id'
  have h := (initialLevel_poly Δ).comp (hs.fst'.fst'.prod hs.snd'.fst')
  refine h.of_enc_eq fun s => congrArg encLevel ?_
  unfold start
  rfl

theorem finish_poly (Δ : ℕ) : ComputableInPolyTime
    (fun p : Setup × Level => finish Δ p.1 p.2) (encProd encSetup encLevel) encMarkedMix := by
  have h := (markLevel_poly Δ).comp ((ComputableInPolyTime.fst encSetup encLevel).fst'.prod
    (ComputableInPolyTime.snd encSetup encLevel))
  refine h.of_enc_eq fun p => congrArg encMarkedMix ?_
  unfold finish
  rfl

abbrev Job (Δ : ℕ) := {p : Query Δ // p.2 < p.1.val.2.1.length}

variable {Δ : ℕ}

abbrev key (j : Job Δ) : Fin j.val.1.val.2.1.length := ⟨j.val.2,j.property⟩
abbrev Actual (j : Job Δ) := D j.val.1.val.1 j.val.1.val.2.1.length Δ
abbrev ActualPort (j : Job Δ) := Fin j.val.1.val.1 × Fin Δ
abbrev actualNet (j : Job Δ) := rawNet (graph j.val.1) (fits j.val.1) (key j)
abbrev actualList (j : Job Δ) := dartList j.val.1.val.1 j.val.1.val.2.1.length Δ
abbrev pivot (hΔ : 3 ≤ Δ) (j : Job Δ) : ActualPort j := insPort (graph j.val.1) (by omega) (key j)
abbrev dep (hΔ : 3 ≤ Δ) (j : Job Δ) : Actual j := insDep (graph j.val.1) (by omega) (key j)
abbrev arr (j : Job Δ) : Actual j := insArr (key j)
abbrev nV (j : Job Δ) : ℕ := j.val.1.val.1 * Δ

variable (hΔ : 3 ≤ Δ)

def entry (j : Job Δ) (h : ℕ) (a : Actual j) :=
  tblF (actualNet j) (pivot hΔ j) (dep hΔ j) (countM Δ j.val.1) (countJ Δ j.val.1)
    (actualList j) h a

def level (j : Job Δ) (h : ℕ) : Level :=
  (actualList j).map fun a => (packDart a, packMix (entry hΔ j h a))

include hΔ in
theorem nV_pos (j : Job Δ) : 1 ≤ nV j := by
  have hn : 1 ≤ j.val.1.val.1 := Nat.zero_lt_of_lt (row_ok j.val.1 (key j)).1
  exact Nat.mul_pos hn (show 0 < Δ by omega)

theorem request_eq (j : Job Δ) :
    (setup Δ j.val).1.2 = (packPort (pivot hΔ j), packDart (arr j), packDart (dep hΔ j)) := by
  have hv : owner j.val.1.val.2.1 true j.val.2 = ((graph j.val.1).fst (key j)).val := by
    change (atRow j.val.1.val.2.1 (key j).val).1 = _
    rw [atRow_eq] <;> rfl
  simp only [setup, request, hv] <;> rfl

theorem setup_darts (j : Job Δ) : (setup Δ j.val).2.1 = (actualList j).map packDart :=
  (darts_eq _ _ _).symm

theorem fetch_level (j : Job Δ) (h : ℕ) (a : Actual j) :
    fetch [] (level hΔ j h) (packDart a) = packMix (entry hΔ j h a) :=
  fetch_pack_map [] packMix (actualList j) (entry hΔ j h) (mem_dartList a)

theorem level_stored (j : Job Δ) (h : ℕ) :
    level hΔ j h =
      (tblStored (actualNet j) (pivot hΔ j) (dep hΔ j)
        (countM Δ j.val.1) (countJ Δ j.val.1) (actualList j) h).map
          (fun p => (packDart p.1,packMix p.2)) := by
  have hd : ∀ a, a ∈ actualList j := fun a => mem_dartList a
  rw [level, tblStored]
  split
  · rename_i he
    simp only [List.map_map, Function.comp_def, entry, tblF_of_le _ _ _ _ _ _ he]
  · rename_i he
    simp only [List.map_map, Function.comp_def, entry,
      tblF_of_lt _ _ _ _ _ _ (lt_of_not_ge he), tblU, fetch_tblStored _ _ _ _ _ hd]

theorem start_eq (j : Job Δ) : start Δ (setup Δ j.val) = level hΔ j (nV j) := by
  have he : Fintype.card (ActualPort j) ≤ nV j := by simp [ActualPort,nV]
  rw [start, initialLevel, setup_darts, List.map_map, level]
  apply List.map_congr_left
  intro a _
  change (packDart a, top (net Δ (runAt j.val.1 (key j))) (packDart a)) = _
  rw [top_pack, entry, tblF_of_le _ _ _ _ _ _ he]

theorem finish_eq (j : Job Δ) : finish Δ (setup Δ j.val) (level hΔ j 1) = markedTable hΔ j.val := by
  rw [finish, request_eq hΔ j]
  change markMix (net Δ (runAt j.val.1 (key j))) (packPort (pivot hΔ j)) (packDart (arr j))
    (fetch [] (level hΔ j 1) (packDart (dep hΔ j))) = _
  rw [fetch_level, markMix_pack, markedTable, dif_pos j.property] <;> rfl

theorem markedTable_of_level
    (h : Realize (encQuery Δ) (fun j : Job Δ => j.val) encLevel (fun j => level hΔ j 1)) :
    ComputableInPolyTime (markedTable hΔ) (encQuery Δ) encMarkedMix := by
  obtain ⟨p,hp,he⟩ := h
  have hs := (finish_poly Δ).comp ((setup_poly Δ).prod hp)
  have hf := ite_decide (in_range_poly Δ) hs (ComputableInPolyTime.const [])
  refine hf.of_enc_eq fun q => congrArg encMarkedMix ?_
  by_cases hq : q.2 < q.1.val.2.1.length
  · let j : Job Δ := ⟨q,hq⟩
    rw [if_pos hq]
    exact (finish_eq hΔ j).symm.trans (congrArg (finish Δ (setup Δ q)) (he j).symm)
  · rw [if_neg hq, markedTable, dif_neg hq]

end FPTASBoth.Ising.DP
