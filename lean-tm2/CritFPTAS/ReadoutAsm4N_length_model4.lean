import CritFPTAS.ReadoutAsm4Defs
import CritFPTAS.RD4V4Lib

/-!
# Proof of `length_model4` (`ReadoutAsm4N_length_model4`)

Reuses `length_key` (`d6phi2Defs.lean:139`) and the v4 name membership bridge (`RD4V4Lib.lean:127`).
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

/-- The frozen `length_model4` statement, proved by `length_key` on a retained record of the name. -/
theorem length_model4_proof (ext : Word d t → ℝ) (hK : K.Ok)
    (horig : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) :
    FieldLength (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7)
      (K.c1WL + 2 * K.g + 4) := by
  classical
  intro n a ha
  change RD4V4.NmT K P X Gn Vl at n
  change n.1.schedIv t H = some a at ha
  obtain ⟨I, hIrec, hkey⟩ := RD4V4.name_rec (K := K) (P := P) (X := X) (Gn := Gn) (Vl := Vl) n
  have hName : I ∈ (RD4V4.In4 K P X Gn Vl).nameSet4 K t :=
    RD4V4.nameSet4_of_nameRecR4 (K := K) (P := P) (X := X) (Gn := Gn) (Vl := Vl) hIrec
  have hI2 : I ∈ univ2 K Gn t :=
    (RD4V4.name_facts (K := K) (P := P) (X := X) (Gn := Gn) (Vl := Vl) hName).2.1
  have hshape : I.base.implicitShape = true := (Finset.mem_filter.mp hName).2
  have haI : (I.key K).schedIv t H = some a := by rw [hkey]; exact ha
  obtain ⟨h1, h2, h3, h4⟩ := length_key K hK Gn horig hI2 hshape haI
  change 1 ≤ n.1.shape.1 ∧ n.1.shape.2.2 ≤ a.len ∧
    a.len ≤ n.1.shape.2.2 + n.1.shape.2.1 + (K.c1WL + 2 * K.g + 4) * n.1.shape.1 ∧
    (∀ x, RD4L.toNKind n.1.kind = NKind.D x → n.1.shape.2.2 ≤ a.off)
  rw [← hkey]
  refine ⟨h1, h2, h3, ?_⟩
  intro x hx
  apply h4 x
  cases hkind : (I.key K).kind <;> simp_all [RD4L.toNKind]

end Model

end CritFPTAS.ReadoutAsm4.N
