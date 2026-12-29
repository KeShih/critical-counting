import FPTASBoth.Ising.Poly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-! Compute both variable iteration bounds in unary, including zero-sized inputs. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.Ising.Final

namespace FPTASBoth.Ising

theorem kPar_eps (n l Δ m : ℕ) : kPar n l Δ (eps m) = errDen n l Δ * (m + 1) := by
  rw [kPar, eps, div_div_eq_mul_div, div_one, ← Nat.cast_mul, Nat.ceil_natCast]

theorem dartCount_poly (Δ : ℕ) : ComputableInPolyTime
    (fun x : Checked Δ => dartCount x.val.1 x.val.2.1.length Δ) (encChecked Δ) encUnary := by
  have hn := vertex_poly.comp (checked_val_poly Δ)
  have hl := length_list' (rows_poly.comp (checked_val_poly Δ))
  exact unary_mul' (ComputableInPolyTime.const 2)
    (unary_add' (unary_mul' hn (ComputableInPolyTime.const (Δ - 1))) hl)

theorem errDen_poly (Δ : ℕ) : ComputableInPolyTime
    (fun x : Checked Δ => errDen x.val.1 x.val.2.1.length Δ) (encChecked Δ) encUnary := by
  have hn := vertex_poly.comp (checked_val_poly Δ)
  have hl := length_list' (rows_poly.comp (checked_val_poly Δ))
  have hp := unary_mul' hn (ComputableInPolyTime.const Δ)
  have ht := (unary_pow 2).comp (dartCount_poly Δ)
  have hs := unary_add' hl (ComputableInPolyTime.const 1)
  exact unary_mul' (unary_mul'
    (unary_mul' (ComputableInPolyTime.const (16 * (Δ - 1) ^ 2)) hp) ht) hs

theorem kPar_poly (Δ : ℕ) : ComputableInPolyTime
    (fun x : Checked Δ => kPar x.val.1 x.val.2.1.length Δ (eps x.val.2.2))
    (encChecked Δ) encUnary := by
  have hm := precision_poly.comp (checked_val_poly Δ)
  have hk := unary_mul' (errDen_poly Δ) (unary_add' hm (ComputableInPolyTime.const 1))
  exact hk.of_enc_eq fun _ => congrArg encUnary (kPar_eps _ _ _ _)

theorem countM_poly (Δ : ℕ) : ComputableInPolyTime (countM Δ) (encChecked Δ) encUnary :=
  unary_mul' (unary_mul' (ComputableInPolyTime.const (4 * (Δ - 1) ^ 2)) (dartCount_poly Δ))
    ((unary_pow Δ).comp (kPar_poly Δ))

theorem countJ_poly (Δ : ℕ) : ComputableInPolyTime (countJ Δ) (encChecked Δ) encUnary := by
  have hlen := unary_add' (unary_log_two.comp (kPar_poly Δ)) (ComputableInPolyTime.const 1)
  have hl := unary_add' (ComputableInPolyTime.const 1)
    (unary_mul' (ComputableInPolyTime.const Δ) hlen)
  exact unary_mul' (ComputableInPolyTime.const (Δ - 1)) hl

end FPTASBoth.Ising

