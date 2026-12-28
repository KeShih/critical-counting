import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Outputs
import CritFPTAS.CA1V2_P3_Base
import CritFPTAS.CA1V2_P3_Values

/-! # P3. Grouping the signed Gibbs sum -/
noncomputable section
namespace CritFPTAS.CA1V2J
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P3
variable {d m : ℕ}

theorem grouped_of_balanced (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (ho : OK (plan hd Q ε h).K ε p x) (w : Word d x.t)
    (hw : x.P.live w) (ρ : Fin x.t → Fin m) (u : U3)
    (hb : ∀ i < rounds (plan hd Q ε h) p x (permanents x.P w), ∀ C : Cut,
      C.Balanced Q (plan hd Q ε h) p x w ρ i) :
    evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Q p.R x.t w ρ) =
      ((finals (plan hd Q ε h) p x (permanents x.P w)).map
        (P3.weight Q (plan hd Q ε h) p x w ρ u)).sum := by
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  apply (grouped_iff hd Q ε h p x ho w hw ρ u).mpr
  refine sum_eq_zero fun i hi => ?_
  have hout := Coordinates.outputs hd Q p x L w ρ ho.1 hg i
  have hr := layer_reads_of_outputs p x w hd Q L ρ ho.1 hg hout
  have hL := layer_of_reads p x w hd hw Q L ρ ho.1 hg hr
  rw [List.map_congr_left (change_eq_loss p x w u hd hw Q L ρ ho.1 hg hL)]
  exact Cut.balance Q L p x w ρ u ho.1 hg (hb i (mem_range.mp hi))

/-- W7 pairs the two interior positions at every layer. At layer zero
the permutation acts on each source occurrence, then the reduction
pairs the surviving events with matching exterior data. -/
theorem P3.Cut.balanced (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (w : Word d x.t) (ρ : Fin x.t → Fin m) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) (C : Cut) (n : ℕ) : C.Balanced Q L p x w ρ n := by
  induction n with
  | zero =>
    apply Cut.base_of_related Q L p x w ρ hr hg
    intro M r h hp
    exact M.related Q (D3.draw w ρ) h hr hp
  | succ n ih =>
    exact Cut.step Q L p x w ρ hd hr hg ih
      (Cut.advances hd Q L p x w ρ hr hg (Cut.pairs hd L p x w hr hg))

/-- The grouped identity for the concrete CA-1 producers. -/
theorem grouped_proof (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (ho : OK (plan hd Q ε h).K ε p x) (w : Word d x.t)
    (hw : x.P.live w) (ρ : Fin x.t → Fin m) (u : U3) :
    evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Q p.R x.t w ρ) =
      ((finals (plan hd Q ε h) p x (permanents x.P w)).map
        (P3.weight Q (plan hd Q ε h) p x w ρ u)).sum := by
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact grouped_of_balanced hd Q ε h p x ho w hw ρ u fun n _ C =>
    C.balanced hd Q L p x w ρ ho.1 hg n

end CritFPTAS.CA1V2J
end
