import FPTASBoth.Comp.Mix

/-! Compression parameters. An unrestricted rational accuracy gives binary
c₀ and X. To produce the unary loop count, use the unary reciprocal ceiling
available on actual rows. Grid denominators remain binary. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS.CompC (c0 bigX gam theta fuel eta1 etaC nCov nSel tauMix kap0 tolB nOut)
namespace FPTASBoth.HardInput.Store.CompAlg

def scaleFromCeil (n t h : ℕ) := 4 * (n + t + 2) * max 1 h

theorem scaleFromCeil_eq (n t : ℕ) (η : ℚ) :
    scaleFromCeil n t ⌈η⁻¹⌉₊ = bigX n t η := rfl

/-- The doubled CIT call uses half of eta1. This equality also holds at
X = 0 by the totalized rational inverse. -/
theorem etaC_magnitude (kc X r : ℕ) :
    ⌈(etaC kc X r)⁻¹⌉₊ = 32 * (r+1) * X^(12*kc+8) := by
  have he : (etaC kc X r)⁻¹ = ((32 * (r+1) * X^(12*kc+8) : ℕ) : ℚ) := by
    rw [etaC,eta1,gam,inv_div,div_div_eq_mul_div,one_div,inv_pow]
    push_cast
    rw [div_eq_mul_inv,inv_inv,mul_pow,← pow_mul,show (6*kc+4)*2 = 12*kc+8 by omega]
    ring
  rw [he,Nat.ceil_natCast]

section
variable {A : Type} {e : A ↪ List Bool} {t n r h X : A → ℕ} {η : A → ℚ}

theorem c0_poly (hη : ComputableInPolyTime η e encRat) :
    ComputableInPolyTime (fun a => c0 (η a)) e encNat := by
  have hp := Arithmetic.ceilNat.comp (rat_inv' hη)
  simp only [c0,max_def]
  exact ite_decide (binary_le' (const 1) hp) hp (const 1)

theorem bigX_poly (hn : ComputableInPolyTime n e encUnary)
    (ht : ComputableInPolyTime t e encUnary) (hη : ComputableInPolyTime η e encRat) :
    ComputableInPolyTime (fun a => bigX (n a) (t a) (η a)) e encNat :=
  binary_mul' (unary_to_binary.comp
    (unary_mul' (const 4) (unary_add' (unary_add' hn ht) (const 2)))) (c0_poly hη)

theorem scaleFromCeil_poly (hn : ComputableInPolyTime n e encUnary)
    (ht : ComputableInPolyTime t e encUnary) (hh : ComputableInPolyTime h e encUnary) :
    ComputableInPolyTime (fun a => scaleFromCeil (n a) (t a) (h a)) e encUnary :=
  unary_mul' (unary_mul' (const 4) (unary_add' (unary_add' hn ht) (const 2)))
    (unary_max.comp ((const 1).prod hh))

theorem gam_poly (kc : ℕ) (hX : ComputableInPolyTime X e encUnary) :
    ComputableInPolyTime (fun a => gam kc (X a)) e encRat :=
  rat_div' (const 1) (rat_mul' (const 2)
    (rat_pow' (rat_natCast.comp (unary_to_binary.comp hX)) (const (6*kc+4))))

theorem theta_poly (kc : ℕ) (hX : ComputableInPolyTime X e encUnary) :
    ComputableInPolyTime (fun a => theta kc (X a)) e encRat :=
  rat_div' (rat_pow' (gam_poly kc hX) (const 4)) (const 4)

theorem fuel_poly (kc : ℕ) (hX : ComputableInPolyTime X e encUnary) :
    ComputableInPolyTime (fun a => fuel kc (X a)) e encUnary :=
  unary_add' (unary_mul' (const 288) ((unary_pow (24*kc+16)).comp hX)) (const 1)

theorem eta1_poly (kc : ℕ) (hX : ComputableInPolyTime X e encUnary)
    (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun a => eta1 kc (X a) (r a)) e encRat :=
  rat_div' (rat_pow' (gam_poly kc hX) (const 2))
    (rat_mul' (const 4) (rat_add' (rat_natCast.comp (unary_to_binary.comp hr)) (const 1)))

theorem etaC_poly (kc : ℕ) (hX : ComputableInPolyTime X e encUnary)
    (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun a => etaC kc (X a) (r a)) e encRat :=
  rat_div' (eta1_poly kc hX hr) (const 2)

theorem etaC_magnitude_poly (kc : ℕ) (hX : ComputableInPolyTime X e encUnary)
    (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun a => ⌈(etaC kc (X a) (r a))⁻¹⌉₊) e encUnary := by
  simp only [etaC_magnitude]
  exact unary_mul' (unary_mul' (const 32) (unary_add' hr (const 1)))
    ((unary_pow (12*kc+8)).comp hX)

theorem nCov_poly (kc : ℕ) (hX : ComputableInPolyTime X e encUnary)
    (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun a => nCov kc (X a) (r a)) e encNat :=
  binary_mul' (binary_mul' (const 32)
    (binary_pow' (binary_add' (unary_to_binary.comp hr) (const 1)) (const 2)))
    (binary_pow' (unary_to_binary.comp hX) (const (12*kc+8)))

theorem nSel_poly (kc : ℕ) (hX : ComputableInPolyTime X e encUnary)
    (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun a => nSel kc (X a) (r a)) e encNat :=
  binary_mul' (binary_mul' (const 8) (binary_add' (unary_to_binary.comp hr) (const 1)))
    (binary_add' (const 8) (binary_mul' (const 1152)
      (binary_pow' (unary_to_binary.comp hX) (const (24*kc+16)))))

theorem tauMix_poly (hη : ComputableInPolyTime η e encRat)
    (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun a => tauMix (η a) (n a)) e encRat :=
  rat_div' (const 1)
    (rat_mul' (rat_mul' (const 8) (rat_natCast.comp (c0_poly hη)))
      (rat_add' (rat_natCast.comp (unary_to_binary.comp hn)) (const 1)))

theorem kap0_poly (ht : ComputableInPolyTime t e encUnary)
    (hη : ComputableInPolyTime η e encRat) :
    ComputableInPolyTime (fun a => kap0 (t a) (η a)) e encRat :=
  rat_div' (const 1) (rat_mul'
    (rat_mul' (const 16) (rat_add' (rat_natCast.comp (unary_to_binary.comp ht)) (const 1)))
    (rat_natCast.comp (c0_poly hη)))

theorem tolB_poly (ht : ComputableInPolyTime t e encUnary)
    (hη : ComputableInPolyTime η e encRat) (hn : ComputableInPolyTime n e encUnary)
    (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun a => tolB (t a) (η a) (n a) (r a)) e encRat :=
  rat_div' (kap0_poly ht hη) (rat_mul'
    (rat_mul' (const 8) (rat_add' (rat_natCast.comp (unary_to_binary.comp hn)) (const 1)))
    (rat_add' (rat_natCast.comp (unary_to_binary.comp hr)) (const 1)))

theorem nOut_poly (ht : ComputableInPolyTime t e encUnary)
    (hη : ComputableInPolyTime η e encRat) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun a => nOut (t a) (η a) (n a)) e encNat :=
  binary_mul' (binary_mul'
    (binary_mul' (const 128) (binary_add' (unary_to_binary.comp ht) (const 1))) (c0_poly hη))
    (binary_add' (unary_to_binary.comp hn) (const 1))

end

#print axioms c0_poly
#print axioms bigX_poly
#print axioms scaleFromCeil_poly
#print axioms gam_poly
#print axioms theta_poly
#print axioms fuel_poly
#print axioms eta1_poly
#print axioms etaC_poly
#print axioms etaC_magnitude
#print axioms etaC_magnitude_poly
#print axioms nCov_poly
#print axioms nSel_poly
#print axioms tauMix_poly
#print axioms kap0_poly
#print axioms tolB_poly
#print axioms nOut_poly
end FPTASBoth.HardInput.Store.CompAlg
