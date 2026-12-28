import CritFPTAS.CA1V2_Asm_P7K
import CritFPTAS.CA1V2_P7K_S2w
import CritFPTAS.CA1V2_P7K_S3w
import CritFPTAS.CA1V2_P7K_S1_1a
import CritFPTAS.CA1V2_P7K_S1_I
import CritFPTAS.CA1V2_P7K_S4_I
import CritFPTAS.CA1V2_P7K_S4_shape
import CritFPTAS.CA1V2_P7K_S6

/-!
# Assembly with P7 reduced to the open P7K pieces (coordinator code)

`headline_of_p7k` with Steps 2, 3, 5 proved (`step2_proof`, `step3_proof`, `step5_proof`),
Step 1 from its pieces (1a proved; 1b, 1c, 1d open), Step 4 from its pieces (DemandTagged proved;
4a `UncoveredPhysSupport`, 4b, 4c, 4d open) and Step 6 from its pieces (6a, 6c, 6d, 6e proved;
6b, 6f, 6g open).  Every remaining hypothesis is a frozen sub-interface `Prop` or one of the four
non-P7 node goals.
-/

namespace CritFPTAS.CA1V2J.Asm
open AH AH.N ReadoutAsm RD14L CA2 MSA

theorem headline_of_pieces
    (h1b : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.Piece1b hd Q ε h p x)
    (h1c : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.Piece1c hd Q ε h p x)
    (h1d : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.Piece1d hd Q ε h p x)
    (h4a : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S4.UncoveredPhysSupport hd Q ε h p x)
    (h4b : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S4.LocalityTables hd Q ε h p x)
    (h4c : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S4.LocalityRows hd Q ε h p x)
    (h4d : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S4.HeatBathCentering hd Q ε h p x)
    (h6b : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S6.MenuProduct hd Q ε h p x)
    (h6f : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S6.K3K8Slot hd Q ε h p x)
    (h6g : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), P7K.S6.K10Assembly hd Q ε h p x)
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
  headline_of_p7k
    (fun hd Q ε h p x => P7K.step1_of_pieces (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p)
      (x := x) P7K.piece1a_proof (h1b hd Q ε h p x) (h1c hd Q ε h p x) (h1d hd Q ε h p x))
    (fun hd Q ε h p x => P7K.step2_proof hd Q ε h p x)
    (fun hd Q ε h p x => P7K.step3_proof hd Q ε h p x)
    (fun hd Q ε h p x => P7K.S4.step4_of_pieces (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p)
      (x := x) (P7K.S4.demandTagged (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p) (x := x))
      (h4a hd Q ε h p x) (h4b hd Q ε h p x) (h4c hd Q ε h p x) (h4d hd Q ε h p x))
    (fun hd Q ε h p x => P7K.S6.step6_of_open (hd := hd) (Q := Q) (ε := ε) (h := h) (p := p)
      (x := x) (h6b hd Q ε h p x) (h6f hd Q ε h p x) (h6g hd Q ε h p x))
    h_kbd h_registers h_normQ

end CritFPTAS.CA1V2J.Asm
