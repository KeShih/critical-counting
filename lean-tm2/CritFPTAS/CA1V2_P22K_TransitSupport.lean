import CritFPTAS.CA1V2_P22K_TransitRaw
import CritFPTAS.CA1V2_P22K_TransitFaces

/-! # P22K. Raw dependencies and physical tags of a retimed part (packets.md:106–123). -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {I J : Part d x.t} (P : Pass L p x v w q σ)

include P in
theorem Pass.support_transport (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) (hIJ : Rel σ I J) {c : D11.Parts x}
    (hc : c ∈ recorded L p x w) (hJ : J ∈ c) :
    (D11.raw L x I).image σ = D11.raw L x J ∧ D11.raw L x I ⊆ range (x.t+1) ∧
    (((D4.declarations L x v I.hist I.recd).flatMap fun z => z.whole.toList).map
      Prod.fst).toFinset =
    (((D4.declarations L x w J.hist J.recd).flatMap fun z => z.whole.toList).map
      Prod.fst).toFinset := by
  obtain ⟨he,hs⟩ := P.raw_transport hr hg hI hIJ hc hJ
  refine ⟨he,hs,?_⟩
  rw [hIJ.recEq]
  have hd := congrArg (fun ds : List (D4.Declaration x.V) =>
    ds.flatMap fun z => z.whole.toList) (P.decl_map hr hg hI hIJ.hist)
  simp only [List.flatMap_map,Wire.whole_trim,Wire.whole_decl] at hd
  rw [hd]

#print axioms Pass.support_transport
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
