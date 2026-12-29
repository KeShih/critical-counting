import DegreeFree.Ising.Input
import FPTASBoth.Ising.DP.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-! The maximum degree, the scan depth and both compression parameters
are computed in unary. The vertex names in the table remain binary. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin

namespace FPTASBoth.Ising.Uniform

theorem degree_list (l : List Row) (i : ℕ) :
    degreeAt l i =
    ((l.flatMap fun r => [r.1,r.2.1]).filter (fun j => decide (j = i))).length := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    unfold degreeAt at *
    by_cases hu : r.1 = i <;> by_cases hv : r.2.1 = i <;>
      simp [ends,hu,hv,ih] <;> omega

theorem degreeU : ComputableInPolyTime
    (fun p : List Row × ℕ => degreeAt p.1 p.2) (encProd (encList encRow) encUnary) encUnary := by
  have hr : ComputableInPolyTime (fun r : Row => [r.1, r.2.1]) encRow (encList encNat) :=
    cons' (ComputableInPolyTime.fst _ _)
      (cons' (ComputableInPolyTime.snd _ _).fst' (const []))
  have hl := ComputableInPolyTime.fst (encList encRow) encUnary
  have hi := unary_to_binary.comp (ComputableInPolyTime.snd (encList encRow) encUnary)
  have ht := (ComputableInPolyTime.snd encNat encNat).decide_eq' (ComputableInPolyTime.fst _ _)
  have hf := filterWith ht hi (flatMapWith (hr.comp (ComputableInPolyTime.snd encUnary encRow))
    (ComputableInPolyTime.snd (encList encRow) encUnary) hl)
  exact (length_list' hf).of_enc_eq fun _ => congrArg encUnary (degree_list _ _)

theorem block_poly : ComputableInPolyTime block encInput encUnary :=
  unary_sub' ((unary_foldl_max 3).comp
    (mapWith degreeU rows_poly (ComputableInPolyTime.range.comp vertex_poly))) (const 1)

def depth (x : Input) := steps x.2.1.length (block x)
def budget (x : Input) := baseCount x.2.1.length (block x) x.2.2
def breadth (x : Input) := width x.2.1.length (block x) x.2.2
def repeats (x : Input) := rounds x.2.1.length (block x) x.2.2

theorem depth_poly : ComputableInPolyTime depth encInput encUnary :=
  unary_add' (unary_mul' block_poly (length_list' rows_poly)) block_poly

theorem budget_poly : ComputableInPolyTime budget encInput encUnary := by
  have hm := length_list' rows_poly
  have hn := unary_mul' (const 2) hm
  have hk := unary_mul' (unary_mul' hn block_poly) block_poly
  have hd := unary_mul' (unary_mul' (const 8) (unary_add' hm (const 1)))
    (unary_add' precision_poly (const 1))
  have hr := unary_mul' (unary_mul'
    (unary_mul' (const 67) (unary_add' depth_poly (const 1)))
    (unary_add' (unary_mul' (const 3) hn) (const 1))) hd
  exact unary_mul' (unary_mul' (const 8) (unary_add' hk (const 1))) ((unary_pow 3).comp hr)

theorem breadth_poly : ComputableInPolyTime breadth encInput encUnary :=
  unary_mul' (unary_mul' (const 4)
    (unary_add' (unary_mul' (const 2) (length_list' rows_poly)) (const 1))) budget_poly

theorem repeats_poly : ComputableInPolyTime repeats encInput encUnary :=
  unary_add' (unary_log_two.comp budget_poly) (const 1)

theorem breadth_pos (x : Input) : 1 ≤ breadth x := width_pos _ _ _

def program (x : Input) : Program (Ix x) (block x) :=
  ⟨layout x,interaction x,breadth x,repeats x⟩

theorem program_eq (x : Input) :
    configure (layout x) (interaction x) x.2.2 = program x := by
  simp [configure,program,Ix,breadth,repeats]

theorem height_eq (x : Input) : height (Ix x) (block x) = depth x := by
  simp [height,depth,steps,Ix]

#print axioms block_poly
#print axioms breadth_poly
end FPTASBoth.Ising.Uniform

namespace FPTASBoth.Realize
variable {E A S : Type} {eA : A ↪ List Bool} {eS : S ↪ List Bool}
  {ρ : E → A} {n : E → ℕ} {state : E → ℕ → S}

/-- A certified unary bound supplies the polynomial needed by the guarded loop. -/
theorem traceU
    (hn : Realize eA ρ encUnary n)
    (h₀ : Realize eA ρ eS (fun x => state x 0))
    (hnext : Realize (encProd eA eS)
      (fun z : {z : E × ℕ // z.2 < n z.1} => (ρ z.val.1, state z.val.1 z.val.2))
      eS (fun z => state z.val.1 (z.val.2+1)))
    {bound : A → ℕ} (hb : ComputableInPolyTime bound eA encUnary)
    (hs : ∀ x i, i ≤ n x → (eS (state x i)).length ≤ bound (ρ x)) :
    Realize eA ρ eS (fun x => state x (n x)) := by
  have hP : PolyBounded (fun a => (eA a).length) bound := by
    simpa only [encUnary_apply,List.length_replicate] using hb.polyBounded_length
  obtain ⟨P,h⟩ := hP.exists_polynomial
  exact trace hn h₀ hnext P (fun x i hi => (hs x i hi).trans (h _))

end FPTASBoth.Realize
