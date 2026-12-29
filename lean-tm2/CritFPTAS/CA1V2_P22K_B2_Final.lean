import CritFPTAS.CA1V2_P22K_B2_Assembly

/-!
# CA-1 v2, P22K B2. PieceB from (B1), row factorization and single-descriptor sweeps

`pieceB_of_B1_rows : PieceB1 → PieceRows → P22.K.PieceB`. `PieceB1` is Kimi's depth field (B1),
verbatim, with the binders of `PieceB`. `PieceRows` asks, for every record skeleton `R` of a
schedule that survives the identifier and sign test and has retained grade, for
`RowFactor R` and `Sweep R` (CA1V2_P22K_B2_Assembly.lean). Everything else of (B2) is proved:
the depth clip, the skeleton split, high-grade skeletons, the filter of auxiliary events
outside the written descriptors, the Fubini regrouping and the identification of the charges.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi

/-- Row factorization and single-descriptor sweeps for all surviving skeletons of retained
grade, with the binders of `PieceB`. -/
def PieceRows : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (T : D11.Signs (plan hd Q ε h) p x),
      T ⊆ chosen (plan hd Q ε h) p x w univ →
      D11.signCost (plan hd Q ε h) p x T ≤ H p x →
      (T : Set (D7.SignAddr (plan hd Q ε h) p x)).Pairwise
        (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
      ∀ R ∈ D4.product ((rows Q (plan hd Q ε h) p x w ρ u).filter isRcd), Ind T R = 1 →
        AH.setE1 (R.map fun a => a.term.pol).prod ∉
          rd5i_I (H p x - D11.signCost (plan hd Q ε h) p x T) →
        RowFactor Q (plan hd Q ε h) p x w ρ u R ∧ Sweep Q (plan hd Q ε h) p x w ρ u R

/-- `(B2)` modulo the ideal from the row factorization and the sweeps. -/
theorem pieceB2_of_rows (hR : PieceRows) : PieceB2 := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hc hp
  have hg : 1 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  exact contracts_of_skeleton T (skeleton_of_rows hg T fun R hR' hI hl =>
    hR hd Q ε h p x hx w hw ρ u T hs hc hp R hR' hI hl)

/-- **PieceB** from (B1), the row factorization and the single-descriptor sweeps. -/
theorem pieceB_of_B1_rows (h1 : PieceB1) (hR : PieceRows) : PieceB :=
  pieceB_of_B1_mod h1 (pieceB2_of_rows hR)

#print axioms pieceB2_of_rows
#print axioms pieceB_of_B1_rows

end CritFPTAS.CA1V2J.P22.K.B2
end
