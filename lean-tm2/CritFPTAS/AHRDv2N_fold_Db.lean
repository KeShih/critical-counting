import CritFPTAS.AHM2v2Defs

/-!
# ahm2v2 node `fold_Db` (FOLD-D): the class-D product of the fold is `Db2`

Frozen statement: `AHRDv2Nodes.lean` (`CritFPTAS.AH.fold_Db`); design report
`formalization/reports/AHM2V2-design.md` §6.  `may_assume`: none.

Proof: on a `D`-name `n` of slot `x` attached to `a`, the folded coefficient is
`C(B_{jx}(η) / foldB j) · coef` with `j = procTime a` (`RDModel2.foldCoef`), so the folded reverse-trial
estimator is `C(B_{jx}(η) / foldB j) · ĉ_{ax}`; times the folded slot value `foldB j ≠ 0` this is
`C(B_{jx}(η)) · ĉ_{ax}`, the v2 increment `wD2`.
-/

namespace CritFPTAS.AH.N2

open Finset MeasureTheory

theorem fold_Db {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m)
    (η : 𝓜.base.ΦHid) (h : 𝓜.base.Hd) (hits : Fin (t + 1) → Fin (H + 1)) :
    𝓜.fold.Db ξ w ρ η h hits = 𝓜.Db2 ξ w ρ η h hits := by
  have hc : ∀ (a : SchedInterval (t + 1) H) (x : Fin d), 𝓜.fold.cHat ξ w ρ η h hits a x =
      MvPolynomial.C (𝓜.Bsl w η (procTime a) x / foldB (procTime a)) *
        𝓜.base.cHat ξ w ρ η h hits a x := by
    intro a x
    change MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ *
      ∑ n ∈ (𝓜.base.namesOf a).filter (fun n => 𝓜.base.nKind n = NKind.D x),
        (if (𝓜.base.nShape n).2.2 = 0 then 1
          else if ((hits (procTime a) : ℕ) = (𝓜.base.nShape n).2.2) then
            MvPolynomial.C (((qRev d κ c (𝓜.base.nShape n).2.2 : ℝ) : ℂ))⁻¹ else 0) *
        (𝓜.foldCoef w ρ η n * (1 + MvPolynomial.C (𝓜.base.ξof h n))) = _
    unfold RDModel.cHat
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_filter.1 hn
    have hIv : 𝓜.base.nIv n = some a := (Finset.mem_filter.1 hn'.1).2
    have hK : 𝓜.base.nKind n = NKind.D x := hn'.2
    have hcoef : 𝓜.foldCoef w ρ η n =
        MvPolynomial.C (𝓜.Bsl w η (procTime a) x / foldB (procTime a)) * 𝓜.base.coef w ρ η n := by
      unfold RDModel2.foldCoef
      rw [hIv, hK]
    rw [hcoef]
    ring
  have hw : ∀ a : SchedInterval (t + 1) H, (∑ x : Fin d,
      MvPolynomial.C ((1 - (d : ℂ) * (if slotChron w (procTime a) = some x then 1 else 0)) *
        foldB (procTime a)) * 𝓜.fold.cHat ξ w ρ η h hits a x) = 𝓜.wD2 ξ w ρ η h hits a := by
    intro a
    unfold RDModel2.wD2
    refine Finset.sum_congr rfl fun x _ => ?_
    have hB := foldB_ne (procTime a : ℕ)
    have e : (1 - (d : ℂ) * (if slotChron w (procTime a) = some x then 1 else 0)) *
        foldB (procTime a) * (𝓜.Bsl w η (procTime a) x / foldB (procTime a)) =
        (1 - (d : ℂ) * (if slotChron w (procTime a) = some x then 1 else 0)) *
          𝓜.Bsl w η (procTime a) x := by
      field_simp
    rw [hc a x, ← mul_assoc, ← map_mul, e]
  change ∏ a ∈ (retained h.1).filter (fun a => a.cls = true), (1 + ∑ x : Fin d,
      MvPolynomial.C ((1 - (d : ℂ) * (if slotChron w (procTime a) = some x then 1 else 0)) *
        foldB (procTime a)) * 𝓜.fold.cHat ξ w ρ η h hits a x) = _
  simp only [hw]
  rfl

end CritFPTAS.AH.N2
