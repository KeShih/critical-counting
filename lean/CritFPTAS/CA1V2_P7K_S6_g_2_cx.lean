import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7K_S6_g_I
import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Product
import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Sum

/-!
# P7K Step 6g2. Choice expansion of one grouping

Each block contributes its stretch rows followed by its terminal rows. The list
of tags in this order enumerates the incidence type without repetitions.
The slot condition fixes the named menus and the grouping fixes the stop menus.
After wiring, the emitting record supplies the same data as the canonical
record at each incidence. The cycle sign and the matrix factor are accounted
for in the permutation sum.

Source projection.md:134–169, cover.md:11, words.md:9–13, placement.md:59.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G
open AH ReadoutAsm CA2 SC.Phi

set_option maxHeartbeats 800000

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

/-- The label placements of a grouping equal its admissible choice sum (K10). -/
theorem groupExpansion_proof_cx : GroupExpansion hd Q ε h p x := by
  intro hx w hw r hr σ hσ js hjs bs hbs u _ φ
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have H := CX.layout_of hd hx.1 hg hr hbs
  have hi := CX.ridOf_inj hd L p x w hx.1 hg (List.mem_filter.mp hr).1
  exact CX.sum_eq hd L p x H hi (CX.swl_iff_genL hd Q ε h p x w hx hr hbs)
    (CX.product_eq hd Q ε h p x hx w hw r hr js bs hbs) hjs σ u φ

end CritFPTAS.CA1V2J.P7K.S6.G
