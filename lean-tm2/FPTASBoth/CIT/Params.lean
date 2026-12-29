import FPTASBoth.CIT.ParamsBinary
import FPTASBoth.CIT.ParamsBounds

/-! A fixed precision record and explicit unary inputs suffice to realize
all ten fields and all subsequent sample counts. Each unary conversion
comes with a value bound before clipping. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN

namespace FPTASBoth.HardInput.CIT
open Parameter

variable {E A : Type} {e : A ↪ List Bool} {σ : E → A}
    {n h m nK r : E → ℕ} {η a b : E → ℚ}

/-- The vertex count is already incorporated into Xb. The program need
only read the latter and the horizon. -/
theorem params_of_base (p : Prec) (hh : Realize e σ encUnary h)
    (hx : Realize e σ encUnary (fun x => Xb (n x) (h x) (η x))) :
    Realize e σ encParams (fun x => params (mkPar p (n x) (h x) (η x))) := by
  have hi : ComputableInPolyTime (fun x : ℕ => x) encUnary encUnary :=
    ComputableInPolyTime.id'
  have hf := ComputableInPolyTime.fst encUnary encUnary
  have hs := ComputableInPolyTime.snd encUnary encUnary
  have hmc := boundedUnary ((hx.pair hh).post (Mcen_binary p hf hs))
    (Mcen_bound p hh.unaryAmount hx.unaryAmount)
  have hma := boundedUnary ((hx.pair hh).post (MA1_binary p hf hs))
    (MA1_bound p hh.unaryAmount hx.unaryAmount)
  have hand := hmc.pair (hma.pair (hh.post (horizon_poly hi)))
  have hz := (hx.post (zetaG_poly p hi)).pair ((hx.post (zetaC_poly hi)).pair hand)
  have hd := (hx.post (dlt_poly p hi)).pair ((hx.post (rho_poly p hi)).pair hz)
  have hj := (hx.post (Jc_poly p hi)).pair ((hx.post (Bc_poly p hi)).pair hd)
  exact (Realize.const σ e encRat (thQ p)).pair hj

theorem mkPar_realize (p : Prec) (_hn : Realize e σ encUnary n)
    (hh : Realize e σ encUnary h)
    (hx : Realize e σ encUnary (fun x => Xb (n x) (h x) (η x))) :
    Realize e σ encParams (fun x => params (mkPar p (n x) (h x) (η x))) :=
  params_of_base p hh hx

theorem MA2_realize (p : Prec) (hn : Realize e σ encUnary n)
    (hh : Realize e σ encUnary h)
    (hx : Realize e σ encUnary (fun x => Xb (n x) (h x) (η x)))
    (hm : Realize e σ encUnary m) :
    Realize e σ encUnary (fun x => (mkPar p (n x) (h x) (η x)).MA2 (m x)) := by
  refine boundedUnary ?_ (MA2_bound p hh.unaryAmount hx.unaryAmount hm.unaryAmount)
  exact ((mkPar_realize p hn hh hx).pair hm).post
    (MA2_binary (ComputableInPolyTime.fst encParams encUnary)
      (ComputableInPolyTime.snd encParams encUnary))

/-- The rational norm inputs are read in binary. Polynomial bounds on the
values of their ceilings suffice to pay for the unary sample count. -/
theorem MA3_realize (p : Prec) (hn : Realize e σ encUnary n)
    (hh : Realize e σ encUnary h)
    (hx : Realize e σ encUnary (fun x => Xb (n x) (h x) (η x)))
    (hk : Realize e σ encUnary nK) (ha : Realize e σ encRat a) (hb : Realize e σ encRat b)
    (hca : PolyBounded (fun x => (e (σ x)).length) (fun x => ⌈a x⌉₊))
    (hcb : PolyBounded (fun x => (e (σ x)).length) (fun x => ⌈b x⌉₊))
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x) :
    Realize e σ encUnary (fun x =>
      (mkPar p (n x) (h x) (η x)).MA3 (nK x : ℚ) (a x) (b x)) := by
  refine boundedUnary ?_ (MA3_bound p hh.unaryAmount hx.unaryAmount hk.unaryAmount
    hca hcb ha₀ hb₀)
  have hf := ComputableInPolyTime.fst (encProd encParams encUnary) (encProd encRat encRat)
  have hs := ComputableInPolyTime.snd (encProd encParams encUnary) (encProd encRat encRat)
  exact (((mkPar_realize p hn hh hx).pair hk).pair (ha.pair hb)).post
    (MA3_binary hf.fst' hf.snd' hs.fst' hs.snd')

theorem MA3_of_caps (p : Prec) (hn : Realize e σ encUnary n)
    (hh : Realize e σ encUnary h)
    (hx : Realize e σ encUnary (fun x => Xb (n x) (h x) (η x)))
    (hk : Realize e σ encUnary nK) (ha : Realize e σ encRat a) (hb : Realize e σ encRat b)
    {ca cb : E → ℕ} (hca : Realize e σ encUnary ca) (hcb : Realize e σ encUnary cb)
    (h₁ : ∀ x, 0 ≤ a x ∧ a x ≤ (ca x : ℚ)) (h₂ : ∀ x, 0 ≤ b x ∧ b x ≤ (cb x : ℚ)) :
    Realize e σ encUnary (fun x =>
      (mkPar p (n x) (h x) (η x)).MA3 (nK x : ℚ) (a x) (b x)) :=
  MA3_realize p hn hh hx hk ha hb
    (hca.unaryAmount.mono fun x => Nat.ceil_le.mpr (h₁ x).2)
    (hcb.unaryAmount.mono fun x => Nat.ceil_le.mpr (h₂ x).2)
    (fun x => (h₁ x).1) (fun x => (h₂ x).1)

theorem Nr_realize (p : Prec) (hn : Realize e σ encUnary n)
    (hh : Realize e σ encUnary h)
    (hx : Realize e σ encUnary (fun x => Xb (n x) (h x) (η x)))
    (hk : Realize e σ encUnary nK) (hr : Realize e σ encUnary r) :
    Realize e σ encUnary (fun x =>
      (mkPar p (n x) (h x) (η x)).Nr (nK x : ℚ) (r x)) := by
  refine boundedUnary ?_ (Nr_bound p hx.unaryAmount hk.unaryAmount hr.unaryAmount)
  have hf := ComputableInPolyTime.fst encParams (encProd encUnary encUnary)
  have hs := ComputableInPolyTime.snd encParams (encProd encUnary encUnary)
  exact ((mkPar_realize p hn hh hx).pair (hk.pair hr)).post
    (Nr_binary hf hs.fst' hs.snd')

#print axioms mkPar_realize
#print axioms MA2_realize
#print axioms MA3_realize
#print axioms MA3_of_caps
#print axioms Nr_realize
end FPTASBoth.HardInput.CIT
