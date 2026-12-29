import FPTASBoth.Ising.Correct
import FPTASBoth.Ising.Insert
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum

/-!
# Polynomial checks and outer Ising loops

The remaining machine premise is a single insertion at a varying index.
The checks, conversion to checked data, product of insertion ratios and
equal-spin factor are included here. Machine.lean applies the TM2 conversion.
-/

open Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

namespace FPTASBoth.Ising

theorem vertex_poly : ComputableInPolyTime (fun x : Input => x.1) encInput encUnary :=
  ComputableInPolyTime.fst _ _

theorem rows_poly : ComputableInPolyTime (fun x : Input => x.2.1) encInput (encList encRow) :=
  (ComputableInPolyTime.snd encUnary (encProd (encList encRow) encUnary)).fst'

theorem precision_poly : ComputableInPolyTime (fun x : Input => x.2.2) encInput encUnary :=
  (ComputableInPolyTime.snd encUnary (encProd (encList encRow) encUnary)).snd'

theorem validRow_poly (Δ : ℕ) : ComputableInPolyTime
    (fun p : ℕ × Row => validRow Δ p.1 p.2) (encProd encUnary encRow) encBool := by
  have hn := unary_to_binary.comp (ComputableInPolyTime.fst encUnary encRow)
  have hr := ComputableInPolyTime.snd encUnary encRow
  have hb := hr.snd'.snd'
  have hu := binary_lt' hr.fst' hn
  have hv := binary_lt' hr.snd'.fst' hn
  have hl := rat_le' (ComputableInPolyTime.const (((Δ : ℚ) - 2) / Δ)) hb
  have hh := rat_le' hb (ComputableInPolyTime.const ((Δ : ℚ) / (Δ - 2)))
  exact bool_and' (bool_and' (bool_and' hu hv) hl) hh

theorem ends_poly : ComputableInPolyTime
    (fun p : ℕ × Row => ends p.1 p.2) (encProd encUnary encRow) encNat := by
  have hi := unary_to_binary.comp (ComputableInPolyTime.fst encUnary encRow)
  have hr := ComputableInPolyTime.snd encUnary encRow
  have hu := hr.fst'.decide_eq' hi
  have hv := hr.snd'.fst'.decide_eq' hi
  have h₁ : ComputableInPolyTime (fun _ : ℕ × Row => 1) (encProd encUnary encRow) encNat :=
    ComputableInPolyTime.const _
  have h₀ : ComputableInPolyTime (fun _ : ℕ × Row => 0) (encProd encUnary encRow) encNat :=
    ComputableInPolyTime.const _
  exact binary_add' (ite_decide hu h₁ h₀) (ite_decide hv h₁ h₀)

theorem degreeAt_poly : ComputableInPolyTime
    (fun p : List Row × ℕ => degreeAt p.1 p.2) (encProd (encList encRow) encUnary) encNat :=
  binary_sum.comp (mapWith ends_poly (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _))

theorem accepts_poly (Δ : ℕ) : ComputableInPolyTime (accepts Δ) encInput encBool := by
  have hrow := allWith (validRow_poly Δ) vertex_poly rows_poly
  have hdeg := allWith (binary_le' degreeAt_poly (ComputableInPolyTime.const Δ))
    rows_poly (ComputableInPolyTime.range.comp vertex_poly)
  exact bool_and' hrow hdeg

theorem sanitize_poly (Δ : ℕ) :
    ComputableInPolyTime (sanitize Δ) encInput (encChecked Δ) := by
  have h : ComputableInPolyTime
      (fun x : Input => if accepts Δ x then x else (0,[],0)) encInput encInput :=
    ComputableInPolyTime.ite (accepts_poly Δ) id' (ComputableInPolyTime.const _)
  refine h.of_enc_eq fun x => ?_
  unfold sanitize
  split <;> simp_all [encChecked]

theorem checked_val_poly (Δ : ℕ) :
    ComputableInPolyTime (fun x : Checked Δ => x.val) (encChecked Δ) encInput :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem factor_poly : ComputableInPolyTime factor encInput encRat := by
  have hr := (ComputableInPolyTime.snd encNat (encProd encNat encRat)).snd'
  have hrow := rat_div' (rat_add' hr (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const 2)
  have hprod := rat_prod.comp ((ComputableInPolyTime.map hrow).comp rows_poly)
  exact rat_mul' (rat_pow' (ComputableInPolyTime.const 2) vertex_poly) hprod

theorem eps_poly : ComputableInPolyTime eps encUnary encRat := by
  have hu := binary_add' unary_to_binary (ComputableInPolyTime.const 1)
  exact rat_div' (ComputableInPolyTime.const 1) (rat_natCast.comp hu)

variable {Δ : ℕ}

private theorem clip_poly {A : Type} {e : A ↪ List Bool} {f : A → ℚ}
    (d : ℕ) (h : ComputableInPolyTime f e encRat) :
    ComputableInPolyTime (fun x => CriticalCounting.Walks.Ising.Final.clip d (f x)) e encRat := by
  have hmin := rat_min.comp
    ((ComputableInPolyTime.const (1 + 1 / (d : ℚ))).prod h)
  have hmax := rat_max.comp
    ((ComputableInPolyTime.const (1 - 1 / (d : ℚ))).prod hmin)
  exact hmax.of_enc_eq fun _ => rfl

theorem clipped_poly (hΔ : 3 ≤ Δ)
    (h : ComputableInPolyTime (rawInsert hΔ) (encQuery Δ) encRat) :
    ComputableInPolyTime (clipped hΔ) (encQuery Δ) encRat := by
  unfold clipped
  exact clip_poly (Δ - 1) h

theorem normalized_poly (hΔ : 3 ≤ Δ)
    (h : ComputableInPolyTime (rawInsert hΔ) (encQuery Δ) encRat) :
    ComputableInPolyTime (normalized Δ) (encChecked Δ) encRat := by
  have hrows := rows_poly.comp (checked_val_poly Δ)
  have hall := ComputableInPolyTime.range.comp (length_list' hrows)
  have hp := rat_prod.comp (mapWith (clipped_poly hΔ h) id' hall)
  exact hp.of_enc_eq fun x => congrArg encRat (normalized_eq hΔ x)

theorem algorithm_poly (hΔ : 3 ≤ Δ)
    (h : ComputableInPolyTime (rawInsert hΔ) (encQuery Δ) encRat) :
    ComputableInPolyTime (algorithm Δ) encInput encRat :=
  ComputableInPolyTime.ite (accepts_poly Δ)
    (rat_mul' factor_poly ((normalized_poly hΔ h).comp (sanitize_poly Δ)))
    (ComputableInPolyTime.const 0)

end FPTASBoth.Ising

