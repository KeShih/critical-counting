import CritFPTAS.CITNM_cx2_prices
import CritFPTAS.CITNM_cx_params
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial

/-! Value bounds for CIT loop counts. All powers used in the bounds
depend only on the precision record. No unary encoding of a variable
rational numerator or denominator is needed. -/
open CritFPTAS CritFPTAS.CITN Turing.MultiTapeTM

namespace FPTASBoth.HardInput.CIT.Parameter
variable {E : Type} {s n h m nK r : E → ℕ} {η a b : E → ℚ}

theorem B_bound (p : Prec)
    (hx : PolyBounded s (fun x => Xb (n x) (h x) (η x))) :
    PolyBounded s (fun x => ⌈(mkPar p (n x) (h x) (η x)).B⌉₊) := by
  have hB := ((PolyBounded.const 2).mul hx).pow
    ((p.kθ + 1) * (4 * p.kp + p.kθ + 9))
  exact hB.mono fun x => CITNM.cx.Bc_ceil p _
    (Nat.one_le_iff_ne_zero.mpr (CITNM.Xb_ne_zero (n x) (h x) (η x)))

theorem Mcen_bound (p : Prec) (hh : PolyBounded s h)
    (hx : PolyBounded s (fun x => Xb (n x) (h x) (η x))) :
    PolyBounded s (fun x => Mcen p (Xb (n x) (h x) (η x)) (h x)) := by
  have h₁ := (PolyBounded.const 8).mul (hh.add (.const 1))
  have h₂ := ((PolyBounded.const 2).mul hx).pow
    (((p.kθ + 1) * (4 * p.kp + p.kθ + 9)) * 5)
  have h₃ := hx.pow ((2 * p.kp + 4) * 2)
  exact ((((h₁.mul h₂).mul h₃).pow 2).add (.const 1)).mono fun x =>
    CITN.N.citN_size_Mcen_le p _ (h x)
      (Nat.one_le_iff_ne_zero.mpr (CITNM.Xb_ne_zero (n x) (h x) (η x)))

theorem MA1_bound (p : Prec) (hh : PolyBounded s h)
    (hx : PolyBounded s (fun x => Xb (n x) (h x) (η x))) :
    PolyBounded s (fun x => MA1 p (Xb (n x) (h x) (η x)) (h x)) := by
  have h₁ := (hh.add (.const 1)).mul (.const 48)
  exact (((h₁.mul (Mcen_bound p hh hx)).pow 2).add (.const 1)).mono fun x =>
    CITNM.cx2.samples_one p _ (h x)

theorem MA2_bound (p : Prec) (hh : PolyBounded s h)
    (hx : PolyBounded s (fun x => Xb (n x) (h x) (η x))) (hm : PolyBounded s m) :
    PolyBounded s (fun x => (mkPar p (n x) (h x) (η x)).MA2 (m x)) := by
  have h₁ := (((B_bound p hx).pow 2).mul (hh.add (.const 1))).mul hm
  have h₂ := (PolyBounded.const 24).mul (hx.pow (p.kθ + p.kp + 2))
  have h₃ := (hx.pow (2*p.kp + 4)).pow 2
  exact ((((h₁.mul h₂).mul h₃).pow 2).add (.const 1)).mono fun x =>
    CITNM.cx2.samples_two p (n x) (h x) (η x) (m x)

theorem MA3_bound (p : Prec) (hh : PolyBounded s h)
    (hx : PolyBounded s (fun x => Xb (n x) (h x) (η x))) (hk : PolyBounded s nK)
    (ha : PolyBounded s (fun x => ⌈a x⌉₊)) (hb : PolyBounded s (fun x => ⌈b x⌉₊))
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x) :
    PolyBounded s (fun x =>
      (mkPar p (n x) (h x) (η x)).MA3 (nK x : ℚ) (a x) (b x)) := by
  have h₁ := (((PolyBounded.const 4).mul hk).mul ha).mul hb
  have h₂ := ((h₁.mul ((B_bound p hx).pow 2)).mul (hh.add (.const 1))).mul hx
  refine ((h₂.pow 2).add (.const 1)).mono fun x =>
    CITNM.cx.ma3_value p (n x) (h x) (η x) (nK x) (a x) (b x) (ha₀ x) (hb₀ x) ?_
  change 0 ≤ Bc p (Xb (n x) (h x) (η x))
  unfold Bc thQ
  positivity

theorem Nr_bound (p : Prec)
    (hx : PolyBounded s (fun x => Xb (n x) (h x) (η x))) (hk : PolyBounded s nK)
    (hr : PolyBounded s r) :
    PolyBounded s (fun x => (mkPar p (n x) (h x) (η x)).Nr (nK x : ℚ) (r x)) := by
  have h₁ := (((PolyBounded.const 4).mul hk).mul (hr.pow 2)).mul hx
  exact (h₁.add (.const 1)).mono fun x =>
    CITN.N.citN_size_Nr_le p (n x) (h x) (η x) (nK x) (r x)

/-- The bound holds for arbitrary lookup indices, including the out-of-range
default. In particular it covers the extra row lookup on the last layer. -/
theorem norm_bound {d : ℕ} (p : Prec) (P : ∀ x, DirectedProblem (Fin (n x)) d)
    (hn : PolyBounded s n) (hh : PolyBounded s h)
    (hx : PolyBounded s (fun x => Xb (n x) (h x) (η x))) (j : E → ℕ) :
    PolyBounded s (fun x => ⌈wNorm (cutAt (P x)
      (citCuts (P x) (mkPar p (n x) (h x) (η x)) (h x)) (j x))⌉₊) := by
  have hm := (((hn.add (.const 1)).mul hn).add (.const 1)).mul (Mcen_bound p hh hx)
  have hlinear := ((PolyBounded.const 2).mul hm).mul (hx.pow (2 * (2 * p.kp + 4)))
  apply (((hm.pow 2).add hlinear).add (.const 2)).mono
  intro x
  have hw := CITNM.WB.wNormM_cutAtM_le (P x) p (n x) (h x) (η x) (j x)
  rw [CITNM.NV.cutAtM_val,CITNM.NV.wNormM_val,CITN.N.citN_size_card_WSt,
    Fintype.card_fin] at hw
  exact CITNM.cx.norm_ceil hw

end FPTASBoth.HardInput.CIT.Parameter
