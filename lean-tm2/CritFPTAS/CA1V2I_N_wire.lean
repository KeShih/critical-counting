import CritFPTAS.CA1V2I_A
import CritFPTAS.ConcreteAN_ncpolyDeg
import CritFPTAS.SCB25Final
import CritFPTAS.ahm2bN_rd5_mean

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset AH ReadoutAsm CA2 SC.KID
set_option maxHeartbeats 2400000
variable {d m : ℕ} {Q : Quadrature d m} {L : Plan d} {p : Par} {x : Instc d}
  (D : Producers Q L p x)

theorem physical_proof
    (h : ∀ w : Word d x.t, x.P.live w → ∀ i,
      (D.key w i).1 = SCB25.bareVtx x.P w (procTime (D.kit.iv i))) :
    Physical D := by
  intro w hw i j e dis
  have hba := bare_path_simple x.P w
  have inj := (SCB25.kid_bareVtx_eq x.P w).2.mp (hba.2 (hba.1 hw))
  have hij : procTime (D.kit.iv i) = procTime (D.kit.iv j) := by
    refine Fin.ext (inj _ _ (Nat.le_of_lt_succ (Fin.isLt _)) (Nat.le_of_lt_succ (Fin.isLt _)) ?_)
    exact (h w hw i).symm.trans ((congrArg Prod.fst e).trans (h w hw j))
  have hp (a : D.kit.Name) : procTime (D.kit.iv a) ∈ D.kit.model.base.pad a :=
    mem_filter.mpr ⟨mem_univ _,AH.N.rd5_mean_procTime_mem _⟩
  exact disjoint_left.mp dis (hp i) (hij.symm ▸ hp j)

theorem kid_proof (ok : L.K.Ok) (gr : Grouped D) (ag : Agreement D) (an : Analytic D)
    (hol : FieldHol D.kit.model L.K.rv) (deg : FieldDeg D.kit.model)
    (cap : ConcreteA.cpolyDegA d x.t p.R ≤ D.kit.du) :
    FieldKid D.kit.model p.R x.Dr p.rb p.bexp x.n x.T := by
  classical
  intro α w hw
  obtain ⟨hu,hc,hpost⟩ := poly_coef_unique x.P Q p.R x.Dr p.rb p.bexp x.n D.kit.du x.T w
  let f := fun (ρ : Fin x.t → Fin m) (a : A3) =>
    ∑ k ∈ range (D.kit.dz+1), D.kit.phi w ρ a k 1
  apply hpost f α
  intro ρ
  obtain ⟨he,h0⟩ := hc ρ (ConcreteA.ncpolyDeg_proof x.P Q p.R _ w ρ cap)
  let ext := (extFull x.P x.Dr p.rb p.bexp x.n x.T x.t w : ℂ)
  let g := fun a => ext * ((AddMonoidAlgebra.coeff (Cpoly x.P Q p.R x.t w ρ) (monoIdx a) : ℝ) : ℂ)
  refine hu (f ρ) g ?_ ?_ α
  · intro a ha
    constructor
    · apply Finset.sum_eq_zero
      intro k _
      exact congrFun (deg w ρ a k (Or.inl ha)) 1
    · simp [g,h0 a ha]
  · intro u
    have hL : D.kit.model.base.phiAt w ρ u 1 1 =
        ∑ a ∈ boxU D.kit.du, u 0 ^ a.1 * u 1 ^ a.2.1 * u 2 ^ a.2.2 * f ρ a := by
      simp only [RDModel.phiAt, f, one_pow, mul_one, Finset.mul_sum]
    have hR : ext * evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Q p.R x.t w ρ) =
        ∑ a ∈ boxU D.kit.du, u 0 ^ a.1 * u 1 ^ a.2.1 * u 2 ^ a.2.2 * g a := by
      rw [he u,Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [g]; ring
    have hv := hol.2.1 (one_mem_tube ok.2.2.1.le)
    rw [← hL,← hR,(an w hw ρ u 1 1 hv).2,ag w hw ρ u,← gr w hw ρ u]
    rfl
#print axioms physical_proof
#print axioms kid_proof
end CritFPTAS.CA1V2J
end
