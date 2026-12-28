import CritFPTAS.CA1V2_P7K_S6_f_Node

/-!
# CA-1 v2, P7K, Step 6, piece 6f. The slot identity in menu form (`K3K8Slot`)

Per slot, the status averages of the labels of `D4.outputs` (CA1V2_D4.lean:283) give agy's
single-slot identities. `outputs_nodes` (6f1, CA1V2_P7K_S6_f_Arms.lean) turns the label sum into
a sum over layout nodes of the rows of the node's arm. Then
* 6f2 `nonMat_sum`: the physical and auxiliary rows are the node terms of agy
  `slot_k3_k4_k7_k8` (CA1V2_P7_alt_agy_Eval.lean:502), which gives part (A);
* 6f3 `mat_sum`: the matrix rows with output `q` and input `e ≠ q` give
  `ρ_q W_q B(q,e)` with `B` of `slotField` (`mat_node`, agy `Bmat_nodeField_eq`, :340).
A slot of weight one has no node (`nodes_empty`). Nothing here reads the sample law: the
identity is pointwise in the sample `η`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open CritFPTAS.SCCutsPre (Cut IsCut)
open F6

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

namespace F6

section RowFacts
variable (x : Instc d)

@[simp] theorem physRow_ch (i : ℕ) (s : Fin d) (path : List x.V) :
    (physRow x i s path).ch = .phys := rfl

@[simp] theorem auxRow_ch (i : ℕ) (s : Fin d) (path : List x.V) (q : D4.Dart x.V) :
    (auxRow x i s path q).ch = .aux := rfl

@[simp] theorem matRow_ch (i : ℕ) (s : Fin d) (path : List x.V) (q e : D4.Dart x.V)
    (test : List (List ℕ)) : (matRow x i s path q e test).ch = .mat := rfl

@[simp] theorem matRow_matIO (i : ℕ) (s : Fin d) (path : List x.V) (q e : D4.Dart x.V)
    (test : List (List ℕ)) :
    (matRow x i s path q e test).matIO = some (D4.dart q, D4.dart e) := rfl

end RowFacts

section Sums
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- **6f2 (label side).** The non-matrix labels of `D4.outputs` are the physical and auxiliary
node terms of agy `slot_k3_k4_k7_k8`. -/
theorem nonMat_sum (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (hb : 2 ≤ (D6.Grid L p x).bblk)
    {i : D6.Index d x.t} {j : ℕ} {s₀ : Fin d} {u₀ : x.V} {n : ℕ}
    (hphys : D6.physical x w i = some (j, s₀)) (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hadj : x.P.GS.Adj (D6.vertex x w j) u₀)
    (hn : D6.weight x w i (some (j, s₀)) ≠ 1 → 1 ≤ n)
    (η : Ω L p x) (sdef : D8.Deform d)
    (he : ∀ sp v, sdef = some (sp, v) → v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk
      (D6.Grid L p x).bblk (D8.T0D (D8.slot x w i n)) sp)
    (g : Option ℕ) :
    (((D4.outputs x w j s₀).filter fun lab => lab.ch ≠ .mat).map fun lab =>
        SCCube.statusAvg (fun q : D8.Dart x => (D6.Grid L p x).hProm (D8.cube L p x η q))
          (outZ L p x w η i n sdef g lab)).sum =
      (∑ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) sdef),
          outN L p x w η i n sdef g (physRow x j s₀ (armPath (D8.slot x w i n) z)) z) +
        ∑ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) sdef),
          ∑ q ∈ SC.Cover.incTags x.P.GS (D8.zVD (D8.slot x w i n) z),
            (D8.phase L p x η q - 1) * SCCube.Bmat (fun _ : Unit =>
              P7.altAgy.nodeField L p x (D8.slot x w i n) sdef η.1.1 g z) () q q
                (D8.cube L p x η) := by
  rw [sum_map_filter]
  by_cases hw1 : D6.weight x w i (some (j, s₀)) = 1
  · have hN := nodes_empty x w hd hphys hroot hw1 (D6.Grid L p x) sdef (n := n)
    rw [hN, Finset.sum_empty, Finset.sum_empty, add_zero]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨lab, -, rfl⟩ := List.mem_map.mp ha
    split_ifs
    · rw [statusAvg_outZ, hN, Finset.sum_empty]
    · rfl
  · obtain ⟨hDu, hcut, -⟩ := P7.altAgy.slot_geom x w hd i hphys hroot hadj hw1 (hn hw1)
    have hadj' : x.P.GS.Adj (D8.slot x w i n).u u₀ := hDu ▸ hadj
    have hN : ∀ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) sdef),
        SCShort.armOf (D8.slot x w i n).u (CompT11.layLab (D8.slot x w i n).c) z =
          some (armPath (D8.slot x w i n) z) ∧
        armPath (D8.slot x w i n) z ∈ D4.arms x w j s₀ false := fun z hz =>
      let h := node_arm x w hDu hroot hadj' hcut (layout_nodes_sub x hz)
      ⟨h.1, h.2.1⟩
    have hpt : ∀ lab ∈ D4.outputs x w j s₀,
        (if decide (lab.ch ≠ .mat) = true then
          SCCube.statusAvg (fun q : D8.Dart x => (D6.Grid L p x).hProm (D8.cube L p x η q))
            (outZ L p x w η i n sdef g lab) else 0) =
        ∑ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) sdef),
          if D8.arm x (D8.slot x w i n) z = some (D4.mainLeg lab) then
            (if lab.ch ≠ .mat then outN L p x w η i n sdef g lab z else 0) else 0 := by
      intro lab _
      by_cases hc : lab.ch ≠ .mat
      · rw [if_pos (decide_eq_true hc), statusAvg_outZ]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [if_pos hc]
      · have hc' : ¬ (decide (lab.ch ≠ .mat) = true) := by simpa using hc
        rw [if_neg hc']
        symm
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [if_neg hc, ite_self]
    rw [List.map_congr_left hpt, outputs_nodes x w (D8.slot x w i n) _ hN,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨-, -, hend⟩ := node_arm x w hDu hroot hadj' hcut (layout_nodes_sub x hz)
    have h1 : (physRow x j s₀ (armPath (D8.slot x w i n) z)).ch ≠ .mat := by simp
    rw [armRows_sum, hend, if_pos h1]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    have h2 : (auxRow x j s₀ (armPath (D8.slot x w i n) z) q).ch ≠ .mat := by simp
    rw [if_pos h2, aux_node L p x w hd hK hb hcut η sdef he g hz j s₀ _ hq, List.sum_eq_zero,
      add_zero]
    intro a ha
    obtain ⟨et, -, rfl⟩ := List.mem_map.mp ha
    simp

/-- **6f3 (one node).** At a node, the matrix rows with output `q₀` and input `e₀ ≠ q₀` give
`ρ_q W_q B_z(q,e)`: near inputs once (`near_node`), remote inputs once through the pin with
last edge `e₀` (`remote_node`, `remote_count`). -/
theorem mat_node (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (hb : 2 ≤ (D6.Grid L p x).bblk)
    {i : D6.Index d x.t} {j : ℕ} {s₀ : Fin d} {u₀ : x.V} {n : ℕ}
    (hDu : (D8.slot x w i n).u = D6.vertex x w j) (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hadj : x.P.GS.Adj (D8.slot x w i n).u u₀)
    (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some (D8.slot x w i n).u) (D8.slot x w i n).c)
    (η : Ω L p x) (sdef : D8.Deform d)
    (he : ∀ sp v, sdef = some (sp, v) → v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk
      (D6.Grid L p x).bblk (D8.T0D (D8.slot x w i n)) sp)
    (g : Option ℕ) {z : SC.Proj.Pos (d - 1)}
    (hz : z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) sdef))
    (q₀ e₀ : D8.Dart x) (hqe : q₀ ≠ e₀) :
    ((armRows x w j s₀ (armPath (D8.slot x w i n) z)).map fun lab =>
        if lab.ch = .mat ∧ lab.matIO = some (D4.dart q₀, D4.dart e₀) then
          outN L p x w η i n sdef g lab z else 0).sum =
      D8.phase L p x η q₀ * D8.matrixW L p x η q₀ * SCCube.Bmat (fun _ : Unit =>
        P7.altAgy.nodeField L p x (D8.slot x w i n) sdef η.1.1 g z) () q₀ e₀
          (D8.cube L p x η) := by
  obtain ⟨-, -, hend⟩ := node_arm x w hDu hroot hadj hcut (layout_nodes_sub x hz)
  have h1 : ¬ ((physRow x j s₀ (armPath (D8.slot x w i n) z)).ch = .mat ∧
      (physRow x j s₀ (armPath (D8.slot x w i n) z)).matIO =
        some (D4.dart q₀, D4.dart e₀)) := by simp
  rw [armRows_sum, hend, if_neg h1, zero_add]
  by_cases hq₀ : q₀ ∈ SC.Cover.incTags x.P.GS (D8.zVD (D8.slot x w i n) z)
  · rw [Finset.sum_eq_single_of_mem q₀ hq₀]
    · have ha : ¬ ((auxRow x j s₀ (armPath (D8.slot x w i n) z) q₀).ch = .mat ∧
          (auxRow x j s₀ (armPath (D8.slot x w i n) z) q₀).matIO =
            some (D4.dart q₀, D4.dart e₀)) := by simp
      rw [if_neg ha, zero_add]
      have hfun : ∀ et ∈ D4.inputs x w j s₀ (D8.zVD (D8.slot x w i n) z),
          (if q₀ = et.1 then 0 else
            if (matRow x j s₀ (armPath (D8.slot x w i n) z) q₀ et.1 et.2).ch = .mat ∧
                (matRow x j s₀ (armPath (D8.slot x w i n) z) q₀ et.1 et.2).matIO =
                  some (D4.dart q₀, D4.dart e₀) then
              outN L p x w η i n sdef g (matRow x j s₀ (armPath (D8.slot x w i n) z) q₀ et.1 et.2) z
            else 0) =
          if et.1 = e₀ then
            outN L p x w η i n sdef g (matRow x j s₀ (armPath (D8.slot x w i n) z) q₀ e₀ et.2) z
          else 0 := by
        intro et _
        by_cases hee : et.1 = e₀
        · have h2 : q₀ ≠ et.1 := hee ▸ hqe
          have h3 : (matRow x j s₀ (armPath (D8.slot x w i n) z) q₀ et.1 et.2).ch = .mat ∧
              (matRow x j s₀ (armPath (D8.slot x w i n) z) q₀ et.1 et.2).matIO =
                some (D4.dart q₀, D4.dart e₀) := by
            rw [hee]; exact ⟨rfl, rfl⟩
          rw [if_neg h2, if_pos h3, if_pos hee, hee]
        · have h3 : ¬ ((matRow x j s₀ (armPath (D8.slot x w i n) z) q₀ et.1 et.2).ch = .mat ∧
              (matRow x j s₀ (armPath (D8.slot x w i n) z) q₀ et.1 et.2).matIO =
                some (D4.dart q₀, D4.dart e₀)) := by
            rintro ⟨-, hio⟩
            simp only [matRow_matIO, Option.some.injEq, Prod.mk.injEq] at hio
            exact hee (dart_inj x hio.2)
          rw [if_neg h3, ite_self, if_neg hee]
      rw [List.map_congr_left hfun, inputs_sum x w j s₀ (D8.zVD (D8.slot x w i n) z) e₀
        (fun test => outN L p x w η i n sdef g
          (matRow x j s₀ (armPath (D8.slot x w i n) z) q₀ e₀ test) z)]
      by_cases he₀ : e₀ ∈ SC.Cover.incTags x.P.GS (D8.zVD (D8.slot x w i n) z)
      · rw [if_pos he₀, List.sum_eq_zero, add_zero]
        · exact near_node L p x w hd hK hb hcut η sdef he g hz j s₀ _ he₀ []
        · intro a ha
          obtain ⟨path', -, rfl⟩ := List.mem_map.mp ha
          exact if_neg fun hc => hc.1 he₀
      · rw [if_neg he₀, zero_add]
        have hpt : ∀ path' ∈ D4.arms x w j s₀ true,
            (if e₀ ∉ SC.Cover.incTags x.P.GS (D8.zVD (D8.slot x w i n) z) ∧
                lastEdge path' = some e₀ then
              outN L p x w η i n sdef g
                (matRow x j s₀ (armPath (D8.slot x w i n) z) q₀ e₀ [path'.map vEnc]) z
            else 0) =
            if lastEdge path' = some e₀ then
              (if ∃ γ ∈ D8.terminals x (D6.Grid L p x) (D8.slot x w i n) sdef,
                  D8.occEdgeD (D8.slot x w i n) γ = e₀ ∧
                    D8.arm x (D8.slot x w i n) γ = some (path'.map vEnc) then
                D8.phase L p x η q₀ * D8.matrixW L p x η q₀ * SCCube.Bmat (fun _ : Unit =>
                  P7.altAgy.nodeField L p x (D8.slot x w i n) sdef η.1.1 g z) () q₀ e₀
                    (D8.cube L p x η)
              else 0)
            else 0 := by
          intro path' _
          rw [remote_node L p x w hd hK hb hcut η sdef he g hz j s₀ _ he₀ path']
          by_cases hl : lastEdge path' = some e₀
          · rw [if_pos ⟨he₀, hl⟩, if_pos hl]
          · rw [if_neg fun hc => hl hc.2, if_neg hl]
        rw [List.map_congr_left hpt, remote_count x w hDu hroot hadj hcut (D6.Grid L p x) sdef e₀]
        split_ifs with hex
        · rfl
        · rw [Bmat_remote_zero L p x w hd hK hb hcut η sdef he g hz he₀ hex, mul_zero]
    · intro b _ hne
      simp [hne, (dart_inj x).eq_iff]
  · rw [Finset.sum_eq_zero, Bmat_nodeField_out L p x _ sdef η.1.1 g z hq₀, mul_zero]
    intro b hb'
    have hne : b ≠ q₀ := fun hbq => hq₀ (hbq ▸ hb')
    simp [hne, (dart_inj x).eq_iff]

/-- **6f3.** The matrix labels with output `q₀` and input `e₀ ≠ q₀` give `ρ_q W_q B(q,e)`
with `B` the (K8) matrix of `slotField`. -/
theorem mat_sum (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (hb : 2 ≤ (D6.Grid L p x).bblk)
    {i : D6.Index d x.t} {j : ℕ} {s₀ : Fin d} {u₀ : x.V} {n : ℕ}
    (hphys : D6.physical x w i = some (j, s₀)) (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hadj : x.P.GS.Adj (D6.vertex x w j) u₀)
    (hn : D6.weight x w i (some (j, s₀)) ≠ 1 → 1 ≤ n)
    (η : Ω L p x) (sdef : D8.Deform d)
    (he : ∀ sp v, sdef = some (sp, v) → v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk
      (D6.Grid L p x).bblk (D8.T0D (D8.slot x w i n)) sp)
    (g : Option ℕ) (q₀ e₀ : D8.Dart x) (hqe : q₀ ≠ e₀) :
    (((D4.outputs x w j s₀).filter fun lab =>
        lab.ch = .mat ∧ lab.matIO = some (D4.dart q₀, D4.dart e₀)).map fun lab =>
      SCCube.statusAvg (fun q : D8.Dart x => (D6.Grid L p x).hProm (D8.cube L p x η q))
        (outZ L p x w η i n sdef g lab)).sum =
      D8.phase L p x η q₀ * D8.matrixW L p x η q₀ * SCCube.Bmat (fun _ : Unit =>
        P7.altAgy.slotField L p x (D8.slot x w i n) sdef η.1.1 g) () q₀ e₀
          (D8.cube L p x η) := by
  rw [Bmat_slotField L p x hK, Finset.mul_sum, sum_map_filter]
  by_cases hw1 : D6.weight x w i (some (j, s₀)) = 1
  · have hN := nodes_empty x w hd hphys hroot hw1 (D6.Grid L p x) sdef (n := n)
    rw [hN, Finset.sum_empty]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨lab, -, rfl⟩ := List.mem_map.mp ha
    split_ifs
    · rw [statusAvg_outZ, hN, Finset.sum_empty]
    · rfl
  · obtain ⟨hDu, hcut, -⟩ := P7.altAgy.slot_geom x w hd i hphys hroot hadj hw1 (hn hw1)
    have hadj' : x.P.GS.Adj (D8.slot x w i n).u u₀ := hDu ▸ hadj
    have hN : ∀ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) sdef),
        SCShort.armOf (D8.slot x w i n).u (CompT11.layLab (D8.slot x w i n).c) z =
          some (armPath (D8.slot x w i n) z) ∧
        armPath (D8.slot x w i n) z ∈ D4.arms x w j s₀ false := fun z hz =>
      let h := node_arm x w hDu hroot hadj' hcut (layout_nodes_sub x hz)
      ⟨h.1, h.2.1⟩
    have hpt : ∀ lab ∈ D4.outputs x w j s₀,
        (if decide (lab.ch = .mat ∧ lab.matIO = some (D4.dart q₀, D4.dart e₀)) = true then
          SCCube.statusAvg (fun q : D8.Dart x => (D6.Grid L p x).hProm (D8.cube L p x η q))
            (outZ L p x w η i n sdef g lab) else 0) =
        ∑ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) sdef),
          if D8.arm x (D8.slot x w i n) z = some (D4.mainLeg lab) then
            (if lab.ch = .mat ∧ lab.matIO = some (D4.dart q₀, D4.dart e₀) then
              outN L p x w η i n sdef g lab z else 0) else 0 := by
      intro lab _
      by_cases hc : lab.ch = .mat ∧ lab.matIO = some (D4.dart q₀, D4.dart e₀)
      · rw [if_pos (decide_eq_true hc), statusAvg_outZ]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [if_pos hc]
      · have hc' : ¬ (decide (lab.ch = .mat ∧ lab.matIO = some (D4.dart q₀, D4.dart e₀)) =
            true) := by simpa using hc
        rw [if_neg hc']
        symm
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [if_neg hc, ite_self]
    rw [List.map_congr_left hpt, outputs_nodes x w (D8.slot x w i n) _ hN]
    exact Finset.sum_congr rfl fun z hz =>
      mat_node L p x w hd hK hb hDu hroot hadj' hcut η sdef he g hz q₀ e₀ hqe

end Sums

end F6

section Proof
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- **Piece 6f `K3K8Slot`.** -/
theorem k3k8Slot_proof : K3K8Slot hd Q ε h p x := by
  intro _ w _ i j s₀ u₀ n hphys hroot hgeom η hσ sdef he g
  have hK := (P6.grid hd Q ε h p x).2.1
  have hb : 2 ≤ (L₀).block.bblk := (ConcreteCA1.L.blocks_pos d (D0.small hd ε)).2
  obtain ⟨hadj, -, -, hn⟩ := hgeom
  dsimp only
  refine ⟨?_, fun q e hqe => F6.mat_sum (L₀) p x w hd hK hb hphys hroot hadj hn η sdef he g q e hqe⟩
  rw [F6.nonMat_sum (L₀) p x w hd hK hb hphys hroot hadj hn η sdef he g, ← add_assoc]
  exact P7.altAgy.slot_k3_k4_k7_k8 (L₀) p x hd hK hb w hphys hroot hadj hn η.1.1 hσ sdef he g
    (D8.cube (L₀) p x η) (D8.phase (L₀) p x η)

end Proof

end CritFPTAS.CA1V2J.P7K.S6
end
