import FPTASBoth.HardQuery
import FPTASBoth.Run

/-! Eliminate the auxiliary budget from the machine statement. Only the public
vertex count and precision are used to supply the bound for a directed visit. -/

open CritFPTAS CritFPTAS.MSA Turing.MultiTapeTM

namespace FPTASBoth.HardInput

variable {d : ℕ}

theorem query_budget (d C : ℕ) :
    Realize encQuery (address (d := d)) Turing.MultiTapeTM.encUnary
      (fun a => (a.x.n + a.x.m + 2) ^ C) := by
  have h : ComputableInPolyTime (fun x : Query => x) encQuery encQuery :=
    ComputableInPolyTime.id'
  have hData := h.fst'.fst'
  have hNM := ComputableInPolyTime.unary_add' hData.fst' hData.snd'.snd'
  have hb := (ComputableInPolyTime.unary_pow C).comp
    (ComputableInPolyTime.unary_add' hNM (ComputableInPolyTime.const 2))
  exact ⟨_,hb,fun _ => rfl⟩

theorem query_of_run (K : MSAConsts d) (hk : BoundsK MSATab.tabQ K)
    (hr : Run (α := fun _ : Visit d => ℚ) encQuery address encRat (fun _ => id) (execution K)) :
    Realize encQuery address encRat (estimate K) := by
  obtain ⟨C,h⟩ := execution_bounds K hk
  have hz := hr.realize (query_budget d C) (fun x => (h x).1)
  simpa only [id_eq,execution_val] using hz

#print axioms query_budget
end FPTASBoth.HardInput
