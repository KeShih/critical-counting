import FPTASBoth.Ising.DP.LevelBound

/-! The outer loop. One level is produced by mapping a single entry
computation over the ordered dart list. The guard of Realize.trace uses
the uniform bit bound proved for all levels. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

namespace FPTASBoth.Ising.DP

abbrev Step (Δ : ℕ) := {z : Job Δ × ℕ // 1 ≤ z.2 ∧ z.2 < nV z.1}
abbrev Work := Setup × State
abbrev encWork : Work ↪ List Bool := encProd encSetup encState
abbrev RowJob (Δ : ℕ) := Σ z : Step Δ, Actual z.val.1
abbrev encRowJob : (Work × Dart) ↪ List Bool := encProd encWork encDart

variable {Δ : ℕ} (hΔ : 3 ≤ Δ)

/-- The height on the tape is the height to produce. The saved level is
exactly one higher. -/
def work (z : Step Δ) : Work :=
  (setup Δ z.val.1.val, z.val.2, level hΔ z.val.1 (z.val.2 + 1))

def rowInput (z : RowJob Δ) : Work × Dart := (work hΔ z.1,packDart z.2)

def rowResult (z : RowJob Δ) : Mix Dart :=
  packMix (entry hΔ z.1.val.1 z.1.val.2 z.2)

theorem step_of_row (hr : Realize encRowJob (rowInput hΔ) encMix (rowResult hΔ)) :
    Realize encWork (work hΔ) encLevel (fun z => level hΔ z.val.1 z.val.2) := by
  obtain ⟨p,hp,he⟩ := hr
  have hw := ComputableInPolyTime.fst encSetup encState
  have hd := hw.snd'.fst'
  have ha := ComputableInPolyTime.snd encWork encDart
  refine ⟨_,mapWith (ha.prod hp) id' hd,?_⟩
  intro z
  change ((setup Δ z.val.1.val).2.1.map fun a => (a,p (work hΔ z,a))) =
    level hΔ z.val.1 z.val.2
  rw [setup_darts, List.map_map, level]
  apply List.map_congr_left
  intro a _
  exact Prod.ext rfl (he ⟨z,a⟩)

abbrev Transition (Δ : ℕ) := {z : Job Δ × ℕ // z.2 < nV z.1 - 1}

theorem state_next
    (hs : Realize encWork (work hΔ) encLevel (fun z => level hΔ z.val.1 z.val.2)) :
    Realize (encProd (encQuery Δ) encState)
      (fun z : Transition Δ => (z.val.1.val,state hΔ z.val.1 z.val.2))
      encState (fun z => state hΔ z.val.1 (z.val.2+1)) := by
  obtain ⟨p,hp,he⟩ := hs
  have hq := ComputableInPolyTime.fst (encQuery Δ) encState
  have ht := ComputableInPolyTime.snd (encQuery Δ) encState
  have hh := unary_sub' ht.fst' (ComputableInPolyTime.const 1)
  have hw := ((setup_poly Δ).comp hq).prod (hh.prod ht.snd')
  refine ⟨_,hh.prod (hp.comp hw),?_⟩
  rintro ⟨⟨j,i⟩,hi⟩
  change i < nV j - 1 at hi
  let z : Step Δ := ⟨(j,nV j - (i+1)),by simp only; omega⟩
  have htgt := he z
  change p (setup Δ j.val,nV j - (i+1),level hΔ j (nV j - (i+1) + 1)) =
    level hΔ j (nV j - (i+1)) at htgt
  rw [show nV j - (i+1) + 1 = nV j - i by omega] at htgt
  change (nV j - i - 1,p (setup Δ j.val,nV j - i - 1,level hΔ j (nV j - i))) =
    (nV j - (i+1),level hΔ j (nV j - (i+1)))
  rw [show nV j - i - 1 = nV j - (i+1) by omega, htgt]

theorem level_one_of_step
    (hs : Realize encWork (work hΔ) encLevel (fun z => level hΔ z.val.1 z.val.2)) :
    Realize (encQuery Δ) (fun j : Job Δ => j.val) encLevel (fun j => level hΔ j 1) := by
  have hn := (setup_poly Δ).snd'.snd'.snd'.snd'
  have hn' : Realize (encQuery Δ) (fun j : Job Δ => j.val) encUnary (fun j => nV j - 1) :=
    ⟨_,unary_sub' hn (ComputableInPolyTime.const 1),fun _ => rfl⟩
  have h₀ : Realize (encQuery Δ) (fun j : Job Δ => j.val) encState (fun j => state hΔ j 0) :=
    ⟨_,hn.prod ((start_poly Δ).comp (setup_poly Δ)),fun j => Prod.ext rfl (start_eq hΔ j)⟩
  obtain ⟨P,hP⟩ := (stateBits_poly Δ).exists_polynomial
  have hf := Realize.trace (state := state hΔ) hn' h₀ (state_next hΔ hs) P
    (fun j i _ => (state_length hΔ j i).trans (hP j.val))
  obtain ⟨p,hp,he⟩ := hf
  refine ⟨_,hp.snd',?_⟩
  intro j
  have hj := nV_pos hΔ j
  change (p j.val).2 = _
  rw [he j]
  change level hΔ j (nV j - (nV j - 1)) = _
  rw [show nV j - (nV j - 1) = 1 by omega]

theorem markedTable_of_row
    (hr : Realize encRowJob (rowInput hΔ) encMix (rowResult hΔ)) :
    ComputableInPolyTime (markedTable hΔ) (encQuery Δ) encMarkedMix :=
  markedTable_of_level hΔ (level_one_of_step hΔ (step_of_row hΔ hr))

end FPTASBoth.Ising.DP
