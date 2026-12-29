import FPTASBoth.HardTermCall
import CritFPTAS.ContactAsmN_tidxL
import CritFPTAS.ContactAsmN_termsQ_bounds

/-! The common precision depends on the sum of absolute scales.
Control this sum by the scaled mixture gauge, independently of the
number, order and signs of the actual terms. Only expand the binary
reciprocal ceiling after clipping to this polynomial bound. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (PolyQ Letter DirectedProblem LPair PublicTable epsN epsN_pos scalePairL)
open CritFPTAS.MSA (MSAConsts BoundsK)
open CritFPTAS.MSARun (tabsR sEsR termSpecsM locC)
open CritFPTAS.KEnum (SuppEnum)
open CritFPTAS.ContactAsm (termsE termOfE sigTot tidxL ell0 termOfE_sigma_eq)
open CritFPTAS.I4 (Kmax Kmax_pos termOf sum_abs_sigma_le)
namespace FPTASBoth.HardInput.Store.Terms

variable {d : ℕ} (K : MSAConsts d)

def massFactor : ℚ := 2 * Kmax K.tab * (6 + 4 * (Fintype.card (Letter d) : ℚ))

theorem massFactor_nonneg : 0 ≤ massFactor K := by
  have hd := K.hd
  have hk := Kmax_pos K.tab (by omega)
  unfold massFactor
  positivity

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 900000 in
theorem total_bound {n : ℕ} (P : DirectedProblem (Fin n) d)
    (tabs : ℕ → PublicTable (Fin n) d) (sEs : (t : ℕ) → SuppEnum (tabs t))
    (x : LPair (Fin n) d n) (t : ℕ) (b : Bool) (ρ : ℕ)
    (hg : ∀ i, (x.1 i).gauge ≤ (ρ : ℚ) ∧ (x.2 i).gauge ≤ (ρ : ℚ)) :
    Block.mass ((termSpecsM (locC K.tab) K.hd P.S.card x t b).val.map fun s => s.σ) ≤
      massFactor K * ((ρ : ℚ) + 1) := by
  classical
  have hmass : Block.mass ((termSpecsM (locC K.tab) K.hd P.S.card x t b).val.map fun s => s.σ) =
      sigTot (termsE K.tab K.hd P tabs sEs x t b) := by
    rw [← source_eq K.tab K.hd P tabs sEs x t b]
    simp only [Block.mass,sigTot,List.map_map,Function.comp_def] <;> rfl
  have hsum : sigTot (termsE K.tab K.hd P tabs sEs x t b) =
      ((tidxL x t).map fun i => |(termOf K.tab P tabs x t b (ell0 K.hd) i).σ|).sum := by
    unfold sigTot termsE
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    show |(termOfE K.tab P tabs sEs x t b (ell0 K.hd) i).τ.σ| = _
    rw [termOfE_sigma_eq]
  obtain ⟨hnd,hall⟩ := CritFPTAS.ContactAsm.N.tidxL_spec (d := d) x t
  have huniv : (tidxL x t).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (hall i)
  rw [hmass,hsum,← List.sum_toFinset _ hnd,huniv]
  exact sum_abs_sigma_le K.tab K.hd P tabs x t b (ell0 K.hd) hg

def reciprocalCap (n m : ℕ) : ℚ :=
  (massFactor K * ((⌈K.c.R d n (epsN m)⌉₊ : ℚ) + 1) + 1) *
    (K.c.etaLT d n (epsN m))⁻¹

theorem reciprocalCap_poly (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    PolyQ (reciprocalCap K) :=
  ((((CritFPTAS.AlgConsts.poly_ceil (K.c.poly_R K.hd hk.2.1)).add (CritFPTAS.PolyQ.const zero_le_one)).smul
    (massFactor_nonneg K)).add (CritFPTAS.PolyQ.const zero_le_one)).mul (K.c.poly_etaLTInv K.hd hk.2.1)

theorem scaled_gauge (hk : BoundsK CritFPTAS.MSATab.tabQ K) (z : Row K) :
    let a := visit K z
    let ρ := ⌈K.c.R d a.x.n (epsN a.x.m)⌉₊
    ∀ i, ((scaled K z).1 i).gauge ≤ (ρ : ℚ) ∧ ((scaled K z).2 i).gauge ≤ (ρ : ℚ) := by
  let a := visit K z
  let R := K.c.R d a.x.n (epsN a.x.m)
  obtain ⟨_,h⟩ := CritFPTAS.MSARun.runE_bounds K hk
  have h0 := h (Fin a.x.n) (problem a) a.x.m a.precision
  rw [Fintype.card_fin] at h0
  have hg := (h0.2 (iteration K z)).2
  have hr : |R| ≤ (⌈R⌉₊ : ℚ) := by
    rw [abs_of_nonneg (zero_le_one.trans
      (K.c.one_le_R a.x.n K.hd hk.2.1 (epsN_pos a.precision)))]
    exact Nat.le_ceil _
  dsimp only
  intro i
  simp only [scaled,scalePairL,CritFPTAS.LRep.scale,CritFPTAS.MixRepT.gauge_scale]
  exact ⟨(mul_le_of_le_one_right (abs_nonneg R) (hg i).1).trans hr,
    (mul_le_of_le_one_right (abs_nonneg R) (hg i).2.1).trans hr⟩

variable (b : Bool)

theorem precision_inv_le (hk : BoundsK CritFPTAS.MSATab.tabQ K) (z : Row K) :
    (precision K b z)⁻¹ ≤ reciprocalCap K (visit K z).x.n (visit K z).x.m := by
  let a := visit K z
  let P := problem a
  let ρ := ⌈K.c.R d a.x.n (epsN a.x.m)⌉₊
  have hsum := total_bound K P (tabsR K (Fin a.x.n) P a.x.n (epsN a.x.m))
    (sEsR K (Fin a.x.n) P a.x.n (epsN a.x.m)) (scaled K z) z.2.val b ρ
    (scaled_gauge K hk z)
  have hη : 0 < eta K z := K.c.etaLT_pos K.hd hk.2.1 (n := a.x.n) a.precision
  rw [precision,Block.tolerance,inv_div,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (add_le_add hsum (show (1 : ℚ) ≤ 1 from le_rfl)) (inv_nonneg.mpr hη.le)

theorem reciprocal_bound (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    ∃ C : ℕ, ∀ w : Member K b,
      let a := visit K w.1
      ⌈(call K b w).η⁻¹⌉₊ ≤ (a.x.n + a.x.m + 2) ^ C := by
  obtain ⟨C,hC⟩ := (reciprocalCap_poly K hk).le_pow
  refine ⟨C,fun w => ?_⟩
  let a := visit K w.1
  have h : (call K b w).η⁻¹ ≤ ((a.x.n : ℚ) + a.x.m + 2) ^ C :=
    (precision_inv_le K b hk w.1).trans (hC a.x.n a.x.m a.precision)
  change ⌈(call K b w).η⁻¹⌉₊ ≤ (a.x.n + a.x.m + 2) ^ C
  apply Nat.ceil_le.2
  exact_mod_cast h

theorem reciprocal_realize (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    Realize encMember (memberInput K b) encUnary (fun w => ⌈(call K b w).η⁻¹⌉₊) := by
  obtain ⟨C,hC⟩ := reciprocal_bound K b hk
  have hu := (Params.budgetPoly C).comp (ComputableInPolyTime.fst encRow encArg).fst'.fst'
  have hη := (ComputableInPolyTime.snd encRow encArg).snd'
  refine ⟨_,binary_min_unary' hu (Params.ceilPoly.comp (rat_inv' hη)),fun w => ?_⟩
  exact min_eq_right (hC w)

theorem magnitude_realize (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    Realize encMember (memberInput K b) encUnary
      (fun w => CritFPTAS.CITN.Xb (call K b w).n (call K b w).h (call K b w).η) :=
  CIT.Xb_realize (η := fun w => (call K b w).η) (order_realize K b)
    (horizon_realize K b) (reciprocal_realize K b hk)

#print axioms massFactor_nonneg
#print axioms total_bound
#print axioms reciprocalCap_poly
#print axioms scaled_gauge
#print axioms precision_inv_le
#print axioms reciprocal_bound
#print axioms reciprocal_realize
#print axioms magnitude_realize
end FPTASBoth.HardInput.Store.Terms
