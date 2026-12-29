import FPTASBoth.CIT.CenterData
import FPTASBoth.Arithmetic
import FPTASBoth.Amounts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-! Exact CIT parameters. X and the horizon are unary inputs. Large
ceilings are computed in binary before their value bounds are used. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN
namespace FPTASBoth.HardInput.CIT

namespace Parameter
variable {A : Type} {e : A ↪ List Bool} {X h n m r : A → ℕ} {a b : A → ℚ}

theorem cast_poly (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x => (n x : ℚ)) e encRat :=
  rat_natCast.comp (unary_to_binary.comp hn)

theorem ceil_succ (ha : ComputableInPolyTime a e encRat) :
    ComputableInPolyTime (fun x => ⌈a x⌉₊ + 1) e encNat :=
  binary_add' (Arithmetic.ceilNat.comp ha) (const 1)

theorem horizon_poly (hh : ComputableInPolyTime h e encUnary) :
    ComputableInPolyTime (fun x => (h x : ℚ) + 1) e encRat :=
  rat_add' (cast_poly hh) (const 1)

theorem Jc_poly (p : Prec) (hx : ComputableInPolyTime X e encUnary) :
    ComputableInPolyTime (fun x => Jc p (X x)) e encUnary :=
  unary_mul' (const ((p.kθ + 1) * (4 * p.kp + p.kθ + 9)))
    (unary_add' (unary_log_two.comp hx) (const 1))

theorem Bc_poly (p : Prec) (hx : ComputableInPolyTime X e encUnary) :
    ComputableInPolyTime (fun x => Bc p (X x)) e encRat :=
  rat_pow' (const (1 + thQ p)) (Jc_poly p hx)

theorem dlt_poly (p : Prec) (hx : ComputableInPolyTime X e encUnary) :
    ComputableInPolyTime (fun x => dlt p (X x)) e encRat :=
  rat_div' (const 1) (rat_pow' (cast_poly hx) (const (2 * p.kp + 4)))

theorem rho_poly (p : Prec) (hx : ComputableInPolyTime X e encUnary) :
    ComputableInPolyTime (fun x => rho p (X x)) e encRat :=
  rat_div' (const 1) (rat_mul' (const 6)
    (rat_pow' (cast_poly hx) (const (p.kθ + p.kp + 2))))

theorem zetaG_poly (p : Prec) (hx : ComputableInPolyTime X e encUnary) :
    ComputableInPolyTime (fun x => zetaG p (X x)) e encRat :=
  rat_div' (rat_pow' (dlt_poly p hx) (const 2)) (rat_mul' (const 24)
    (rat_pow' (cast_poly hx) (const (p.kθ + p.kp + 2))))

theorem zetaC_poly (hx : ComputableInPolyTime X e encUnary) :
    ComputableInPolyTime (fun x => zetaC (X x)) e encRat :=
  rat_div' (const 1) (cast_poly hx)

theorem factor_poly (p : Prec) (hx : ComputableInPolyTime X e encUnary)
    (hh : ComputableInPolyTime h e encUnary) :
    ComputableInPolyTime (fun x => 8 * ((h x : ℚ) + 1) * ((Jc p (X x) : ℚ) + 1) *
      Bc p (X x) ^ 4) e encRat :=
  rat_mul' (rat_mul' (rat_mul' (const 8) (horizon_poly hh))
    (horizon_poly (Jc_poly p hx))) (rat_pow' (Bc_poly p hx) (const 4))

theorem Mcen_binary (p : Prec) (hx : ComputableInPolyTime X e encUnary)
    (hh : ComputableInPolyTime h e encUnary) :
    ComputableInPolyTime (fun x => Mcen p (X x) (h x)) e encNat :=
  ceil_succ (rat_pow' (rat_div' (factor_poly p hx hh)
    (rat_pow' (dlt_poly p hx) (const 2))) (const 2))

theorem zetaA_poly (p : Prec) (hx : ComputableInPolyTime X e encUnary)
    (hh : ComputableInPolyTime h e encUnary) :
    ComputableInPolyTime (fun x => zetaA p (X x) (h x)) e encRat :=
  rat_div' (rat_pow' (rat_div' (rat_pow' (dlt_poly p hx) (const 2))
    (factor_poly p hx hh)) (const 2)) (const 48)

theorem MA1_binary (p : Prec) (hx : ComputableInPolyTime X e encUnary)
    (hh : ComputableInPolyTime h e encUnary) :
    ComputableInPolyTime (fun x => MA1 p (X x) (h x)) e encNat :=
  ceil_succ (rat_pow' (rat_div' (horizon_poly hh) (zetaA_poly p hx hh)) (const 2))

/-- The last three ceilings can use the encoded parameters directly. -/
theorem MA2_binary {q : A → Params}
    (hq : ComputableInPolyTime q e encParams) (hm : ComputableInPolyTime m e encUnary) :
    ComputableInPolyTime (fun x => ⌈((q x).2.2.1 ^ 2 * (q x).2.2.2.2.2.2.2.2.2 *
      (m x : ℚ) / (q x).2.2.2.2.2.1) ^ 2⌉₊ + 1) e encNat :=
  ceil_succ (rat_pow' (rat_div' (rat_mul' (rat_mul'
    (rat_pow' hq.snd'.snd'.fst' (const 2)) hq.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd')
      (cast_poly hm)) hq.snd'.snd'.snd'.snd'.snd'.fst') (const 2))

theorem MA3_binary {q : A → Params} (hq : ComputableInPolyTime q e encParams)
    (hn : ComputableInPolyTime n e encUnary) (ha : ComputableInPolyTime a e encRat)
    (hb : ComputableInPolyTime b e encRat) :
    ComputableInPolyTime (fun x => ⌈(4 * (n x : ℚ) * a x * b x * (q x).2.2.1 ^ 2 *
      (q x).2.2.2.2.2.2.2.2.2 / (q x).2.2.2.2.2.2.1) ^ 2⌉₊ + 1) e encNat :=
  ceil_succ (rat_pow' (rat_div' (rat_mul' (rat_mul'
    (rat_mul' (rat_mul' (rat_mul' (const 4) (cast_poly hn)) ha) hb)
    (rat_pow' hq.snd'.snd'.fst' (const 2))) hq.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd')
    hq.snd'.snd'.snd'.snd'.snd'.snd'.fst') (const 2))

theorem Nr_binary {q : A → Params} (hq : ComputableInPolyTime q e encParams)
    (hn : ComputableInPolyTime n e encUnary) (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun x => ⌈4 * (n x : ℚ) * (r x : ℚ) ^ 2 /
      (q x).2.2.2.2.2.2.1⌉₊ + 1) e encNat :=
  ceil_succ (rat_div' (rat_mul' (rat_mul' (const 4) (cast_poly hn))
    (rat_pow' (cast_poly hr) (const 2))) hq.snd'.snd'.snd'.snd'.snd'.snd'.fst')

/-- Clip to a polynomial before writing unary digits. The bound is needed
only on the supplied environment. It implies equality there, while the
raw machine stays polynomial on every input. -/
theorem boundedUnary {E : Type} {σ : E → A} {f : E → ℕ}
    (hf : Realize e σ encNat f)
    (hb : PolyBounded (fun x => (e (σ x)).length) f) :
    Realize e σ encUnary f := by
  obtain ⟨P,hP⟩ := hb.exists_polynomial
  obtain ⟨g,hg,he⟩ := hf
  refine ⟨_,binary_min_unary' ((unary_eval P).comp (encoding_length e)) hg,?_⟩
  intro x
  change min (P.eval (e (σ x)).length) (g (σ x)) = f x
  rw [he,min_eq_right (hP x)]

end Parameter

/-- A unary reciprocal ceiling suffices to form the base. Its inverse
rational, whose bit length may be unrelated to its magnitude, is not
needed by the parameter computation. -/
theorem Xb_realize {E A : Type} {e : A ↪ List Bool} {σ : E → A}
    {n h : E → ℕ} {η : E → ℚ}
    (hn : Realize e σ encUnary n) (hh : Realize e σ encUnary h)
    (hc : Realize e σ encUnary (fun x => ⌈(η x)⁻¹⌉₊)) :
    Realize e σ encUnary (fun x => Xb (n x) (h x) (η x)) := by
  obtain ⟨u,hu,eu⟩ := hn
  obtain ⟨v,hv,ev⟩ := hh
  obtain ⟨w,hw,ew⟩ := hc
  refine ⟨_,unary_mul' (unary_mul' (unary_mul' (const 64)
    ((unary_pow 2).comp (unary_add' hu (const 2))))
    (unary_add' hv (const 1))) (unary_add' hw (const 1)),?_⟩
  intro x
  change 64 * (u (σ x) + 2) ^ 2 * (v (σ x) + 1) * (w (σ x) + 1) = _
  simp only [eu,ev,ew,Xb]

#print axioms Xb_realize
end FPTASBoth.HardInput.CIT
