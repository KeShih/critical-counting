import CritFPTAS.CA1V2_P7K_S6_d
import CritFPTAS.CA1V2_P7K_S6_e

/-!
# CA-1 v2, P7K, Step 6. Assembly of the proved pieces

Pieces 6a (`matrixTail_proof`), 6c (`collapseTerms_proof`), 6d (`collapseB22_proof`) and
6e (`z4One_proof`) are proved (CA1V2_P7K_S6_a/c/d/e.lean). `step6_of_open` gives `Step6` from the
three open pieces 6b `MenuProduct`, 6f `K3K8Slot` and 6g `K10Assembly` (CA1V2_P7K_S6_I.lean).
Plan and status: reports/P7K-S6-plan.md.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6

variable {d m : ℕ} (hd : 2 ≤ d) (Q : AH.Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : ReadoutAsm.Par) (x : ReadoutAsm.Instc d)

/-- **Step 6 from the three open pieces.** -/
theorem step6_of_open (h6b : MenuProduct hd Q ε h p x) (h6f : K3K8Slot hd Q ε h p x)
    (h6g : K10Assembly hd Q ε h p x) : Step6 hd Q ε h p x :=
  step6_of_pieces p x hd Q ε h (matrixTail_proof p x hd Q ε h) h6b
    (collapseTerms_proof p x hd Q ε h) (collapseB22_proof p x hd Q ε h)
    (z4One_proof p x hd Q ε h) h6f h6g

end CritFPTAS.CA1V2J.P7K.S6
end
