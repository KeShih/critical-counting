import CritFPTAS.ReadoutAsm4Defs
import CritFPTAS.RD4V4N_coef4_locl

/-!
# Proof of `pcent_model4` (`ReadoutAsm4N_pcent_model4`)

Reuses `RD4V4.impMono_congr` (`RD4V4N_coef4_locl.lean:36`), finite sum commutation and `CiPCent4`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ReadoutAsm4.N

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

section Model

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
  (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
  (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (RD4V4.muH4 K P X Gn Vl)]
  (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
  (Ci : RD4L.ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
  (rq : Word d t → (Fin t → Fin m) → RD4L.HdT K X (Tag := Tag) →
    RD4L.ReqDatum (Finset (RD4V4.PcT K P X Gn Vl) × Finset (RD4V4.NmT K P X Gn Vl)) t Qlen d)
  (R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (RD4L.HdT K X (Tag := Tag))
    (RD4V4.NmT K P X Gn Vl) (wK (RD4V4.N4 K P X Gn Vl)))

/-- The frozen `pcent_model4` statement, by recordwise centring after finite sum commutation. -/
theorem pcent_model4_proof (ext : Word d t → ℝ) (hL : RD4V4.ImpFacLocal K P X Gn Vl)
    (hC : CiPCent4 K P X Gn Vl H Qd Ci) :
    FieldPcent (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) := by
  classical
  intro n a ha hP w ρ η
  change RD4V4.NmT K P X Gn Vl at n
  change n.1.schedIv t H = some a at ha
  change RD4L.toNKind n.1.kind = NKind.P at hP
  have hkind : n.1.kind = NK.P := by
    cases hk : n.1.kind <;> simp_all [RD4L.toNKind]
  change ∑ w' : Word d t, ∑ ρ' : Fin t → Fin m,
      (if (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ∧
          (∀ k : Fin t, (k : ℕ) ∉ a.times → letterAt w k = letterAt w' k ∧
            ρ (Fin.rev k) = ρ' (Fin.rev k))
        then ((∏ k ∈ univ.filter (fun k : Fin t => (k : ℕ) ∈ a.times),
          (d : ℝ) * genLaw Qd (letterAt w' k) (ρ' (Fin.rev k)) : ℝ) : ℂ) else 0) •
        RD4V4.coef4 K P X Gn Vl Ci w' ρ' η n = 0
  simp_rw [RD4V4.coef4, Finset.smul_sum]
  calc
    (∑ w' : Word d t, ∑ ρ' : Fin t → Fin m,
      ∑ I ∈ ((RD4V4.In4 K P X Gn Vl).nameRecR4 K t).filter (fun I => I.key K = n.1),
        (if (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ∧
            (∀ k : Fin t, (k : ℕ) ∉ a.times → letterAt w k = letterAt w' k ∧
              ρ (Fin.rev k) = ρ' (Fin.rev k))
          then ((∏ k ∈ univ.filter (fun k : Fin t => (k : ℕ) ∈ a.times),
            (d : ℝ) * genLaw Qd (letterAt w' k) (ρ' (Fin.rev k)) : ℝ) : ℂ) else 0) •
          RD4V4.impMono K P X Gn Vl (w', ρ') I η.1 η.2
            (Ci.at w' ρ' (Hid2.drop K X.toV2 η.1) I n.1)) =
        ∑ w' : Word d t,
          ∑ I ∈ ((RD4V4.In4 K P X Gn Vl).nameRecR4 K t).filter (fun I => I.key K = n.1),
            ∑ ρ' : Fin t → Fin m,
              (if (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ∧
                  (∀ k : Fin t, (k : ℕ) ∉ a.times → letterAt w k = letterAt w' k ∧
                    ρ (Fin.rev k) = ρ' (Fin.rev k))
                then ((∏ k ∈ univ.filter (fun k : Fin t => (k : ℕ) ∈ a.times),
                  (d : ℝ) * genLaw Qd (letterAt w' k) (ρ' (Fin.rev k)) : ℝ) : ℂ) else 0) •
                RD4V4.impMono K P X Gn Vl (w', ρ') I η.1 η.2
                  (Ci.at w' ρ' (Hid2.drop K X.toV2 η.1) I n.1) := by
      apply Finset.sum_congr rfl
      intro w' _
      exact Finset.sum_comm
    _ = ∑ I ∈ ((RD4V4.In4 K P X Gn Vl).nameRecR4 K t).filter (fun I => I.key K = n.1),
          ∑ w' : Word d t, ∑ ρ' : Fin t → Fin m,
            (if (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ∧
                (∀ k : Fin t, (k : ℕ) ∉ a.times → letterAt w k = letterAt w' k ∧
                  ρ (Fin.rev k) = ρ' (Fin.rev k))
              then ((∏ k ∈ univ.filter (fun k : Fin t => (k : ℕ) ∈ a.times),
                (d : ℝ) * genLaw Qd (letterAt w' k) (ρ' (Fin.rev k)) : ℝ) : ℂ) else 0) •
              RD4V4.impMono K P X Gn Vl (w', ρ') I η.1 η.2
                (Ci.at w' ρ' (Hid2.drop K X.toV2 η.1) I n.1) := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro I hI
      have hIrec : I ∈ (RD4V4.In4 K P X Gn Vl).nameRecR4 K t := (Finset.mem_filter.mp hI).1
      calc
        (∑ w' : Word d t, ∑ ρ' : Fin t → Fin m,
          (if (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ∧
              (∀ k : Fin t, (k : ℕ) ∉ a.times → letterAt w k = letterAt w' k ∧
                ρ (Fin.rev k) = ρ' (Fin.rev k))
            then ((∏ k ∈ univ.filter (fun k : Fin t => (k : ℕ) ∈ a.times),
              (d : ℝ) * genLaw Qd (letterAt w' k) (ρ' (Fin.rev k)) : ℝ) : ℂ) else 0) •
            RD4V4.impMono K P X Gn Vl (w', ρ') I η.1 η.2
              (Ci.at w' ρ' (Hid2.drop K X.toV2 η.1) I n.1)) =
            ∑ w' : Word d t, ∑ ρ' : Fin t → Fin m,
              ((if (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ∧
                  (∀ k : Fin t, (k : ℕ) ∉ a.times → letterAt w k = letterAt w' k ∧
                    ρ (Fin.rev k) = ρ' (Fin.rev k))
                then ((∏ k ∈ univ.filter (fun k : Fin t => (k : ℕ) ∈ a.times),
                  (d : ℝ) * genLaw Qd (letterAt w' k) (ρ' (Fin.rev k)) : ℝ) : ℂ) else 0) *
                Ci.at w' ρ' (Hid2.drop K X.toV2 η.1) I n.1) •
              RD4V4.impMono K P X Gn Vl (w, ρ) I η.1 η.2 1 := by
          apply Finset.sum_congr rfl
          intro w' _
          apply Finset.sum_congr rfl
          intro ρ' _
          split_ifs with hc
          · have hag : RD4L.ImpAgree (I.key K) (w', ρ') (w, ρ) := by
              rw [(Finset.mem_filter.mp hI).2]
              unfold RD4L.ImpAgree
              rw [hkind]
              exact Vals2.slotAll_congr fun τ => (hc.1 τ).symm
            rw [RD4V4.impMono_congr K P X Gn Vl hL hIrec hag η.1 η.2 rfl]
            unfold RD4V4.impMono
            simp only [MvPolynomial.smul_eq_C_mul, map_mul, one_mul]
            ring
          · simp
        _ = (∑ w' : Word d t, ∑ ρ' : Fin t → Fin m,
              (if (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ∧
                  (∀ k : Fin t, (k : ℕ) ∉ a.times → letterAt w k = letterAt w' k ∧
                    ρ (Fin.rev k) = ρ' (Fin.rev k))
                then ((∏ k ∈ univ.filter (fun k : Fin t => (k : ℕ) ∈ a.times),
                  (d : ℝ) * genLaw Qd (letterAt w' k) (ρ' (Fin.rev k)) : ℝ) : ℂ) else 0) *
                Ci.at w' ρ' (Hid2.drop K X.toV2 η.1) I n.1) •
              RD4V4.impMono K P X Gn Vl (w, ρ) I η.1 η.2 1 := by
          symm
          simp only [Finset.sum_smul]
        _ = 0 := by
          rw [hC n a ha hkind I hI w ρ (Hid2.drop K X.toV2 η.1)]
          exact zero_smul _ _

end Model

end CritFPTAS.ReadoutAsm4.N
