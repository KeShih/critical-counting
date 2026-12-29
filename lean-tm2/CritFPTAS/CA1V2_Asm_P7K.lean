import CritFPTAS.CA1V2_Asm
import CritFPTAS.CA1V2_P7K_I
import CritFPTAS.CA1V2_P7K_S5

/-!
# Assembly with P7 reduced to the open P7K steps (coordinator code)

`CA1V2_Asm.headline_of` with the P7 field `agreement` replaced by Steps 1, 2, 3, 4, 6
of `CA1V2_P7K_I` (Step 5 is proved: `P7K.step5_proof`), through `P7K.agreement_of_steps`.
-/

namespace CritFPTAS.CA1V2J.Asm
open AH AH.N ReadoutAsm RD14L CA2 MSA

theorem headline_of_p7k
    (h1 : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.Step1 hd Q ε h p x)
    (h2 : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.Step2 hd Q ε h p x)
    (h3 : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.Step3 hd Q ε h p x)
    (h4 : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.Step4 hd Q ε h p x)
    (h6 : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.Step6 hd Q ε h p x)
    (h_kbd : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        let 𝓜 := (make hd Q ε h p x).kit.model
        let K := (plan hd Q ε h).K
        SCB25.KBDBody hd x.P Q 𝓜.base.phiAt K.ρu K.ν K.rv K.CB x.n x.T)
    (h_registers : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        let D := make hd Q ε h p x
        Exchange D (middle D (aux hd Q ε h p x)) (readSum D))
    (h_normQ : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        let K := (plan hd Q ε h).K
        FieldNormQ (make hd Q ε h p x).kit.model K.ru K.rz K.rvv K.re K.CQs p.Ccap x.n x.s) :
    MilestoneAHeadline κA MilestoneAAsm.pureFixed MilestoneAAsm.mirrorFixed :=
  headline_of
    (fun hd Q ε h p x hx => P7K.agreement_of_steps hd Q ε h p x hx
      (h1 hd Q ε h p x) (h2 hd Q ε h p x) (h3 hd Q ε h p x) (h4 hd Q ε h p x)
      (P7K.step5_proof hd Q ε h p x) (h6 hd Q ε h p x))
    h_kbd h_registers h_normQ

end CritFPTAS.CA1V2J.Asm
