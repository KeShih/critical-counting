import CritFPTAS.SCB26Defs
import CritFPTAS.SCLargeFinal
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCTransportFinal

/-!
# SC-B26 node proof: `frozenZ_isPathCost`

Proves `SCB26.N.frozenZ_isPathCost` (`SCB26Nodes.lean:23`, `transport.md:3`, `A5-VERDICT.md` §5).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.N

open Finset Real
open CritFPTAS.SCB26

private theorem isPathCost_listSum {d : ℕ} :
    ∀ (Zs : List SCTransport.PathFam), Zs ≠ [] → (∀ Z ∈ Zs, SCTransport.IsPathCost d Z) →
      SCTransport.IsPathCost d (fun V _ _ G _ P => (Zs.map (fun Z => Z V G P)).sum)
  | [], hne, _ => absurd rfl hne
  | [Z], _, hZ => by
    simpa using hZ Z (List.mem_singleton_self Z)
  | Z :: Z' :: rest, _, hZ => by
    have hhead : SCTransport.IsPathCost d Z := hZ Z (List.mem_cons_self ..)
    have htail : SCTransport.IsPathCost d
        (fun V _ _ G _ P => ((Z' :: rest).map (fun W => W V G P)).sum) :=
      isPathCost_listSum (Z' :: rest) (by simp)
        (fun W hW => hZ W (List.mem_cons_of_mem _ hW))
    simpa using SCTransport.isPathCost_add hhead htail

private lemma pcN1b_list_nonneg {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) :
    ∀ (etas : List ℝ), (∀ η ∈ etas, 0 < η) →
      0 ≤ (etas.map (fun η => SCPathCount.pcN1b d η V G P)).sum
  | [], _ => le_rfl
  | η :: rest, hetas => by
    have hη : 0 < η := hetas η (List.mem_cons_self ..)
    obtain ⟨_, _, _, hB⟩ := SCPathCount.n1b hd η hη
    have h1 : 1 ≤ SCPathCount.pcN1b d η V G P := (hB V G hdeg).1 P
    have hrest := pcN1b_list_nonneg hd G hdeg P rest (fun x hx => hetas x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    linarith

private lemma pcN1b_mem_le_sum {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) :
    ∀ (etas : List ℝ), (∀ η ∈ etas, 0 < η) →
      ∀ η ∈ etas, SCPathCount.pcN1b d η V G P ≤
        (etas.map (fun η' => SCPathCount.pcN1b d η' V G P)).sum
  | [], _, _, hmem => by cases hmem
  | a :: rest, hetas, η, hmem => by
    have hrest0 := pcN1b_list_nonneg hd G hdeg P rest
      (fun x hx => hetas x (List.mem_cons_of_mem _ hx))
    obtain ⟨_, _, _, hBa⟩ := SCPathCount.n1b hd a (hetas a (List.mem_cons_self ..))
    have ha1 : 1 ≤ SCPathCount.pcN1b d a V G P := (hBa V G hdeg).1 P
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · linarith
    · have ih := pcN1b_mem_le_sum hd G hdeg P rest
        (fun x hx => hetas x (List.mem_cons_of_mem _ hx)) η hmem'
      linarith

/-- Node proof for `frozenZ_isPathCost` (`transport.md:3`, `A5-VERDICT.md` §5). -/
theorem frozenZ_isPathCost_proof {d : ℕ} (hd : 2 ≤ d) : FrozenZStmt d := by
  refine ⟨isPathCost_listSum, ?_⟩
  obtain ⟨Ch, hCh, hP4⟩ := SCCutsPre.p4_charge hd
  obtain ⟨K₀, hK₀, hTB2⟩ := SCTransportB.pc_zTB2 hd
  refine ⟨K₀, hK₀, fun K c₀ Cj etas hK hc₀ hetas => ?_⟩
  have hTB2_pc : SCTransport.IsPathCost d
      (fun V _ _ G _ P => SCTransportB.zTB2 G d K c₀ Cj (SCCutsPre.cutCharge G d) P) :=
    hTB2 K hK Ch c₀ Cj hCh hc₀ (fun V _ _ G _ => SCCutsPre.cutCharge G d)
      (fun V _ _ G _ hdeg => (hP4 V G hdeg).1)
      (fun V _ _ G _ hdeg => (hP4 V G hdeg).2.1)
  have hN1a_pc : SCTransport.IsPathCost d (SCPathCount.pcN1a d) := SCPathCount.n1a hd
  have hbase_pc : SCTransport.IsPathCost d
      (fun V _ _ G _ P => SCTransportB.zTB2 G d K c₀ Cj (SCCutsPre.cutCharge G d) P +
        SCPathCount.pcN1a d V G P) :=
    SCTransport.isPathCost_add hTB2_pc hN1a_pc
  have hzB26_pc : SCTransport.IsPathCost d (zB26 d K c₀ Cj etas) := by
    rcases etas with _ | ⟨η, rest⟩
    · refine SCTransport.isPathCost_mono_live (fun V _ _ G _ hdeg P => ?_)
        (fun V _ _ G _ _ P _ => ?_) hbase_pc
      · obtain ⟨_, _, _, hH⟩ := hbase_pc
        simpa [zB26] using (hH V G hdeg).1 P
      · simp [zB26]
    · have hlist : SCTransport.IsPathCost d
          (fun V _ _ G _ P => ((η :: rest).map (fun η' => SCPathCount.pcN1b d η' V G P)).sum) := by
        have h1 := isPathCost_listSum ((η :: rest).map (SCPathCount.pcN1b d))
          (by simp) (fun Z hZ => by
            obtain ⟨η', hη', rfl⟩ := List.mem_map.1 hZ
            exact SCPathCount.n1b hd η' (hetas η' hη'))
        simpa [List.map_map, Function.comp_def] using h1
      exact SCTransport.isPathCost_add hbase_pc hlist
  refine ⟨hzB26_pc, fun V _ _ G _ hdeg P => ?_⟩
  have hchg0 : ∀ x : V, 0 ≤ SCCutsPre.cutCharge G d x := fun x => ((hP4 V G hdeg).1 x).1
  have hth0 : 0 ≤ SCTransport.thetaDy G d K (SCTransport.setA G P) :=
    SCLarge.thetaDy_nonneg' G d K (SCTransport.setA G P)
  have hV0_nonneg : ∀ v : V, 0 ≤ SCCutsPre.V0c G d v := fun v =>
    SCLarge.V0_nonneg' G d hchg0 v
  have hV0_sum0 : 0 ≤ ∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v :=
    Finset.sum_nonneg fun v _ => hV0_nonneg v
  have hhFix_sum0 : 0 ≤ ∑ v ∈ SCTransport.setA G P,
      SCTransportB.hFix G d c₀ Cj (SCCutsPre.cutCharge G d) v :=
    Finset.sum_nonneg fun v _ => SCTransportB.hFix_nonneg G d c₀ Cj (SCCutsPre.cutCharge G d) v
  obtain ⟨_, _, _, hN1aH⟩ := hN1a_pc
  have hN1a1 : 1 ≤ SCPathCount.pcN1a d V G P := (hN1aH V G hdeg).1 P
  have hetas0 : 0 ≤ (etas.map (fun η => SCPathCount.pcN1b d η V G P)).sum :=
    pcN1b_list_nonneg hd G hdeg P etas hetas
  have hsub : P.toFinset ⊆ SCTransport.setA G P := Finset.subset_union_left
  have hP_le_A : ∑ x ∈ P.toFinset, SCCutsPre.V0c G d x ≤
      ∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hV0_nonneg v
  have heq : zB26 d K c₀ Cj etas V G P =
      (1 + SCTransport.thetaDy G d K (SCTransport.setA G P) +
        ∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v +
        ∑ v ∈ SCTransport.setA G P, SCTransportB.hFix G d c₀ Cj (SCCutsPre.cutCharge G d) v) +
      SCPathCount.pcN1a d V G P +
      (etas.map (fun η => SCPathCount.pcN1b d η V G P)).sum := rfl
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · unfold zN5Fam; linarith
  · unfold SCLarge.zL; show 1 + SCTransport.thetaDy G d K (SCTransport.setA G P) +
      ∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v + SCPathCount.pcN1a d V G P ≤ _; linarith
  · unfold SCTransportB.zTB1; show 1 + SCTransport.thetaDy G d K (SCTransport.setA G P) +
      ∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v ≤ _; linarith
  · unfold SCTransportB.zTB2 SCTransportB.zTB1
    show 1 + SCTransport.thetaDy G d K (SCTransport.setA G P) +
      ∑ v ∈ SCTransport.setA G P, SCCutsPre.V0c G d v +
      ∑ v ∈ SCTransport.setA G P, SCTransportB.hFix G d c₀ Cj (SCCutsPre.cutCharge G d) v ≤ _
    linarith
  · intro η hη
    have hmem := pcN1b_mem_le_sum hd G hdeg P etas hetas η hη
    linarith

end CritFPTAS.SCB26.N
