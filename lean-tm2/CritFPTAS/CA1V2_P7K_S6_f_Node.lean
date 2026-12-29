import CritFPTAS.CA1V2_P7K_S6_f_Arms

/-!
# CA-1 v2, P7K, Step 6, piece 6f, part 2. Node values of the output labels

At a layout node `z` of a slot (weight `≠ 1`), the status averages of `D8.output`
(CA1V2_D8.lean:198) on the rows of the node's arm are the (K8) node quantities of agy
(`Bmat_nodeField_eq`, CA1V2_P7_alt_agy_Eval.lean:340): an auxiliary row at `q ∈ Q_z` gives
`(ρ_q − 1) B_z(q,q)` (`aux_node`), a matrix row with near input `e ∈ Q_z` gives
`ρ_q W_q B_z(q,e)` (`near_node`), a matrix row with a remote input gives the same entry exactly
when its test leg is the arm of the pin with last edge `e` (`remote_node`, `remote_count`).
`Bmat` of `slotField` is the sum over nodes (`Bmat_slotField`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.F6
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open CritFPTAS.SCCutsPre (Cut IsCut)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-! ### Linearity of the status average -/

section Status
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem statusAvg_sum {ι : Type*} (π : E → ℝ) (s : Finset ι) (F : ι → (E → Bool) → ℂ) :
    SCCube.statusAvg π (fun pm => ∑ z ∈ s, F z pm) = ∑ z ∈ s, SCCube.statusAvg π (F z) := by
  unfold SCCube.statusAvg
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem statusAvg_ite (π : E → ℝ) (c : Prop) [Decidable c] (F : (E → Bool) → ℂ) :
    SCCube.statusAvg π (fun pm => if c then F pm else 0) =
      if c then SCCube.statusAvg π F else 0 := by
  split_ifs <;> simp [SCCube.statusAvg]

theorem statusAvg_mul_left (π : E → ℝ) (c : ℂ) (F : (E → Bool) → ℂ) :
    SCCube.statusAvg π (fun pm => c * F pm) = c * SCCube.statusAvg π F := by
  unfold SCCube.statusAvg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun pm _ => by ring

theorem statusAvg_zero (π : E → ℝ) : SCCube.statusAvg π (fun _ => (0 : ℂ)) = 0 := by
  simp [SCCube.statusAvg]

end Status

/-! ### The inputs of a site and the remote pins -/

section Inputs
variable (x : Instc d) (w : Word d x.t)

/-- The input list of `D4.inputs` (CA1V2_D4.lean:270) read at one dart `e0`: once at `[]` if
`e0` is near, else once per arm in `D4.arms … true` with last edge `e0`. -/
theorem inputs_sum (i : ℕ) (s : Fin d) (z : x.V) (e0 : D4.Dart x.V)
    (F : List (List ℕ) → ℂ) :
    ((D4.inputs x w i s z).map fun et => if et.1 = e0 then F et.2 else 0).sum =
      (if e0 ∈ SC.Cover.incTags x.P.GS z then F [] else 0) +
      ((D4.arms x w i s true).map fun path =>
        if e0 ∉ SC.Cover.incTags x.P.GS z ∧ lastEdge path = some e0 then F [path.map vEnc]
        else 0).sum := by
  unfold D4.inputs
  dsimp only
  rw [List.map_append, List.sum_append]
  congr 1
  · rw [List.map_map]
    have hfun : ((fun et : D4.Dart x.V × List (List ℕ) => if et.1 = e0 then F et.2 else 0) ∘
        fun e => (e, ([] : List (List ℕ)))) = fun e => if e = e0 then F [] else 0 := by
      funext e; rfl
    rw [hfun, Finset.sum_map_toList, Finset.sum_ite_eq']
  · rw [sum_map_filterMap]
    congr 1
    refine List.map_congr_left fun path _ => ?_
    unfold lastEdge
    rcases hr : path.reverse with _ | ⟨v, _ | ⟨a, rest⟩⟩
    · simp
    · simp
    · dsimp only
      by_cases hva : (v, a) ∈ SC.Cover.incTags x.P.GS z
      · have hne : ¬ (e0 ∉ SC.Cover.incTags x.P.GS z ∧ some (v, a) = some e0) := by
          rintro ⟨hn, he⟩
          exact hn (Option.some.inj he ▸ hva)
        rw [if_pos hva, if_neg hne]
        rfl
      · rw [if_neg hva]
        by_cases he : (v, a) = e0
        · have hc : e0 ∉ SC.Cover.incTags x.P.GS z ∧ some (v, a) = some e0 :=
            ⟨he ▸ hva, by rw [he]⟩
          rw [if_pos hc]
          simp [he]
        · have hne : ¬ (e0 ∉ SC.Cover.incTags x.P.GS z ∧ some (v, a) = some e0) := by
            rintro ⟨-, he'⟩
            exact he (Option.some.inj he')
          rw [if_neg hne]
          simp [he]

variable {j : ℕ} {s : Fin d} {u₀ : x.V} {D : D8.SlotD x.V d}
  (hDu : D.u = D6.vertex x w j) (hroot : D4.slotRoot x w j s = some u₀)
  (hadj : x.P.GS.Adj D.u u₀) (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some D.u) D.c)
include hDu hroot hadj hcut

/-- Among the remote arms with last edge `e0`, exactly the arm of the pin with edge `e0` (if
any) is the test leg of a pin (`occEdgeD` injective on pins, agy `occEdgeD_props`). -/
theorem remote_count (K : PhiConst2) (sdef : D8.Deform d) (e0 : D8.Dart x) (c : ℂ) :
    ((D4.arms x w j s true).map fun path => if lastEdge path = some e0 then
        (if ∃ γ ∈ D8.terminals x K D sdef, D8.occEdgeD D γ = e0 ∧
            D8.arm x D γ = some (path.map vEnc) then c else 0) else 0).sum =
      if ∃ γ ∈ D8.terminals x K D sdef, D8.occEdgeD D γ = e0 then c else 0 := by
  classical
  have hinj := (P7.altAgy.occEdgeD_props (K := K) hcut sdef).1
  by_cases hex : ∃ γ ∈ D8.terminals x K D sdef, D8.occEdgeD D γ = e0
  · obtain ⟨γ0, hγ0, hocc⟩ := hex
    obtain ⟨A, harm, hmem, hlast⟩ := pin_arm x w hDu hroot hadj hcut hγ0
    have hiff : ∀ path : List x.V,
        (lastEdge path = some e0 ∧ ∃ γ ∈ D8.terminals x K D sdef, D8.occEdgeD D γ = e0 ∧
          D8.arm x D γ = some (path.map vEnc)) ↔ A = path := by
      intro path
      constructor
      · rintro ⟨-, γ, hγ, hγocc, hγarm⟩
        have hγe : γ = γ0 := hinj (Finset.mem_union_left _ hγ) (Finset.mem_union_left _ hγ0)
          (hγocc.trans hocc.symm)
        subst hγe
        rw [harm, Option.some.injEq] at hγarm
        exact map_vEnc_inj x hγarm
      · rintro rfl
        exact ⟨hlast.trans (congrArg some hocc), γ0, hγ0, hocc, harm⟩
    rw [if_pos ⟨γ0, hγ0, hocc⟩]
    have hpt : ∀ path ∈ D4.arms x w j s true,
        (if lastEdge path = some e0 then
          (if ∃ γ ∈ D8.terminals x K D sdef, D8.occEdgeD D γ = e0 ∧
            D8.arm x D γ = some (path.map vEnc) then c else 0) else 0) =
        if A = path then c else 0 := by
      intro path _
      by_cases h1 : lastEdge path = some e0
      · by_cases h2 : ∃ γ ∈ D8.terminals x K D sdef, D8.occEdgeD D γ = e0 ∧
            D8.arm x D γ = some (path.map vEnc)
        · rw [if_pos h1, if_pos h2, if_pos ((hiff path).mp ⟨h1, h2⟩)]
        · rw [if_pos h1, if_neg h2, if_neg fun h => h2 ((hiff path).mpr h).2]
      · rw [if_neg h1, if_neg fun h => h1 ((hiff path).mpr h).1]
    rw [List.map_congr_left hpt, ← List.sum_toFinset _ (arms_nodup x w j s true),
      Finset.sum_ite_eq]
    simp [List.mem_toFinset.mpr hmem]
  · rw [if_neg hex]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨path, -, rfl⟩ := List.mem_map.mp ha
    split_ifs with h1 h2
    · obtain ⟨γ, hγ, hγo, -⟩ := h2
      exact absurd ⟨γ, hγ, hγo⟩ hex
    · rfl
    · rfl

end Inputs

/-! ### Node values -/

section Nodes
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- `Bmat` of the slot field is the sum of the node `Bmat`s (agy `nodeField_C2`). -/
theorem Bmat_slotField (hK : (D6.Grid L p x).Ok) (D : D8.SlotD x.V d) (sdef : D8.Deform d)
    (σ : Finset x.V) (g : Option ℕ) (q e₀ : D8.Dart x) (u : D8.Dart x → ℝ) :
    SCCube.Bmat (fun _ : Unit => P7.altAgy.slotField L p x D sdef σ g) () q e₀ u =
      ∑ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) D sdef),
        SCCube.Bmat (fun _ : Unit => P7.altAgy.nodeField L p x D sdef σ g z) () q e₀ u := by
  unfold SCCube.Bmat SCCube.pderiv P7.altAgy.slotField
  have hd_z : ∀ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) D sdef),
      DifferentiableAt ℝ (fun t => P7.altAgy.nodeField L p x D sdef σ g z q
        (Function.update u e₀ t)) (u e₀) := by
    intro z _
    have h1 := ((P7.altAgy.nodeField_C2 L p x hK D sdef σ g z q).differentiable (by norm_num)
      (Function.update u e₀ (u e₀))).hasFDerivAt
    exact (h1.comp_hasDerivAt (u e₀) (hasDerivAt_update u e₀ (u e₀))).differentiableAt
  rw [deriv_fun_sum hd_z, Finset.sum_neg_distrib]

/-- Off `Q_z` the node field vanishes (`SCCube.k8Field`). -/
theorem Bmat_nodeField_out (D : D8.SlotD x.V d) (sdef : D8.Deform d) (σ : Finset x.V)
    (g : Option ℕ) (z : SC.Proj.Pos (d - 1)) {q : D8.Dart x}
    (hq : q ∉ SC.Cover.incTags x.P.GS (D8.zVD D z)) (e₀ : D8.Dart x) (u : D8.Dart x → ℝ) :
    SCCube.Bmat (fun _ : Unit => P7.altAgy.nodeField L p x D sdef σ g z) () q e₀ u = 0 := by
  have h0 : P7.altAgy.nodeField L p x D sdef σ g z q = fun _ => 0 := by
    funext v
    simp [P7.altAgy.nodeField, SCCube.k8Field, hq]
  simp [SCCube.Bmat, SCCube.pderiv, h0]

/-- A slot of weight one has a leaf layout (agy `slot_k3_k4_k7_k8`, first case). -/
theorem nodes_empty (hd : 2 ≤ d) {i : D6.Index d x.t} {j : ℕ} {s₀ : Fin d} {u₀ : x.V}
    {n : ℕ} (hphys : D6.physical x w i = some (j, s₀)) (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hw1 : D6.weight x w i (some (j, s₀)) = 1) (K : PhiConst2) (sdef : D8.Deform d) :
    SC.Proj.nodes (D8.layout x K (D8.slot x w i n) sdef) = ∅ := by
  have hT0 : SCLevels.truncCut (D6.cut x w i (some (j, s₀))) n = ⟨∅, {[]}, fun _ => u₀⟩ := by
    simp [D6.cut, hw1, hroot, D6.pin, SCLevels.truncCut]
  have hDc : (D8.slot x w i n).c =
      D8.cutC x.P (SCLevels.truncCut (D6.cut x w i (some (j, s₀))) n) := by
    simp [D8.slot, hphys]
  have hS0 : (D8.slot x w i n).c.S = ∅ := by
    rw [hDc]; exact P7.altAgy.cutC_S_empty x hd (by rw [hT0])
  have hT0_leaf : D8.T0D (D8.slot x w i n) = Probe2Layout.PTree.leaf := by
    unfold D8.T0D CompT11.layT; simp [CompT11.treeOf, hS0]
  have hlay_leaf : D8.layout x K (D8.slot x w i n) sdef = Probe2Layout.PTree.leaf := by
    cases sdef with
    | none => exact hT0_leaf
    | some sv => simp [D8.layout, hT0_leaf, SC.Proj.shortAt]
  rw [hlay_leaf]; simp [SC.Proj.nodes]

/-- The status average of one row's output at one node (the summand of `outZ`). -/
def outN (η : Ω L p x) (i : D6.Index d x.t) (n : ℕ) (sdef : D8.Deform d) (g : Option ℕ)
    (r : RowD) (z : SC.Proj.Pos (d - 1)) : ℂ :=
  SCCube.statusAvg (fun q : D8.Dart x => (D6.Grid L p x).hProm (D8.cube L p x η q))
    (fun pm => D8.output L p x η r (D8.slot x w i n)
      (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) sdef) z pm
      (D8.heat x (D6.Grid L p x) (D8.slot x w i n) sdef
        (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) sdef) η.1.1 g z))

theorem statusAvg_outZ (η : Ω L p x) (i : D6.Index d x.t) (n : ℕ) (sdef : D8.Deform d)
    (g : Option ℕ) (r : RowD) :
    SCCube.statusAvg (fun q : D8.Dart x => (D6.Grid L p x).hProm (D8.cube L p x η q))
        (outZ L p x w η i n sdef g r) =
      ∑ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) sdef),
        if D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r) then
          outN L p x w η i n sdef g r z else 0 := by
  rw [show outZ L p x w η i n sdef g r = fun pm =>
      ∑ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) sdef),
        if D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r) then
          D8.output L p x η r (D8.slot x w i n)
            (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) sdef) z pm
            (D8.heat x (D6.Grid L p x) (D8.slot x w i n) sdef
              (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) sdef) η.1.1 g z)
        else 0 from rfl, statusAvg_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact statusAvg_ite _ _ _

variable (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (hb : 2 ≤ (D6.Grid L p x).bblk)
  {i : D6.Index d x.t} {n : ℕ} {u₀ : x.V}
  (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some (D8.slot x w i n).u) (D8.slot x w i n).c)
  (η : Ω L p x) (sdef : D8.Deform d)
  (he : ∀ sp v, sdef = some (sp, v) → v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk
    (D6.Grid L p x).bblk (D8.T0D (D8.slot x w i n)) sp)
  (g : Option ℕ) {z : SC.Proj.Pos (d - 1)}
  (hz : z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) sdef))
include hd hK hb hcut he hz

/-- An auxiliary row at `q ∈ Q_z`: `(ρ_q − 1) B_z(q,q)` (agy `Bmat_nodeField_eq`, near case). -/
theorem aux_node (j : ℕ) (s₀ : Fin d) (path : List x.V) {q : D8.Dart x}
    (hq : q ∈ SC.Cover.incTags x.P.GS (D8.zVD (D8.slot x w i n) z)) :
    outN L p x w η i n sdef g (auxRow x j s₀ path q) z =
      (D8.phase L p x η q - 1) * SCCube.Bmat (fun _ : Unit =>
        P7.altAgy.nodeField L p x (D8.slot x w i n) sdef η.1.1 g z) () q q (D8.cube L p x η) := by
  have hB := P7.altAgy.Bmat_nodeField_eq L p x hd hK hb hcut sdef he η.1.1 g hz q q
    (D8.cube L p x η)
  simp only [if_pos hq] at hB
  rw [hB, ← statusAvg_mul_left]
  unfold outN
  refine congrArg (SCCube.statusAvg (fun q : D8.Dart x => (D6.Grid L p x).hProm (D8.cube L p x η q))) ?_
  funext pm
  simp only [D8.output, auxRow, physRow, Option.getD_some, undart_dart]

/-- A matrix row with near input `e ∈ Q_z`: `ρ_q W_q B_z(q,e)`. -/
theorem near_node (j : ℕ) (s₀ : Fin d) (path : List x.V) {q₀ e₀ : D8.Dart x}
    (he₀ : e₀ ∈ SC.Cover.incTags x.P.GS (D8.zVD (D8.slot x w i n) z)) (test : List (List ℕ)) :
    outN L p x w η i n sdef g (matRow x j s₀ path q₀ e₀ test) z =
      D8.phase L p x η q₀ * D8.matrixW L p x η q₀ * SCCube.Bmat (fun _ : Unit =>
        P7.altAgy.nodeField L p x (D8.slot x w i n) sdef η.1.1 g z) () q₀ e₀ (D8.cube L p x η) := by
  have hB := P7.altAgy.Bmat_nodeField_eq L p x hd hK hb hcut sdef he η.1.1 g hz q₀ e₀
    (D8.cube L p x η)
  simp only [if_pos he₀] at hB
  rw [hB, ← statusAvg_mul_left]
  unfold outN
  refine congrArg (SCCube.statusAvg (fun q : D8.Dart x => (D6.Grid L p x).hProm (D8.cube L p x η q))) ?_
  funext pm
  simp only [D8.output, matRow, auxRow, physRow, Option.getD_some, undart_dart, if_pos he₀]

/-- A matrix row with a remote input `e ∉ Q_z`: the full entry `ρ_q W_q B_z(q,e)` if its test
leg is the arm of a pin with last edge `e`, else zero. -/
theorem remote_node (j : ℕ) (s₀ : Fin d) (path : List x.V) {q₀ e₀ : D8.Dart x}
    (he₀ : e₀ ∉ SC.Cover.incTags x.P.GS (D8.zVD (D8.slot x w i n) z)) (path' : List x.V) :
    outN L p x w η i n sdef g (matRow x j s₀ path q₀ e₀ [path'.map vEnc]) z =
      if ∃ γ ∈ D8.terminals x (D6.Grid L p x) (D8.slot x w i n) sdef,
          D8.occEdgeD (D8.slot x w i n) γ = e₀ ∧
            D8.arm x (D8.slot x w i n) γ = some (path'.map vEnc) then
        D8.phase L p x η q₀ * D8.matrixW L p x η q₀ * SCCube.Bmat (fun _ : Unit =>
          P7.altAgy.nodeField L p x (D8.slot x w i n) sdef η.1.1 g z) () q₀ e₀ (D8.cube L p x η)
      else 0 := by
  have hB := P7.altAgy.Bmat_nodeField_eq L p x hd hK hb hcut sdef he η.1.1 g hz q₀ e₀
    (D8.cube L p x η)
  simp only [if_neg he₀] at hB
  split_ifs with hC
  · have hex : ∃ γ ∈ D8.terminals x (D6.Grid L p x) (D8.slot x w i n) sdef,
        D8.occEdgeD (D8.slot x w i n) γ = e₀ := by
      obtain ⟨γ, hγ, hocc, -⟩ := hC
      exact ⟨γ, hγ, hocc⟩
    simp only [if_pos hex] at hB
    rw [hB, ← statusAvg_mul_left]
    unfold outN
    refine congrArg (SCCube.statusAvg (fun q : D8.Dart x => (D6.Grid L p x).hProm (D8.cube L p x η q))) ?_
    funext pm
    simp only [D8.output, matRow, auxRow, physRow, Option.getD_some, undart_dart, if_neg he₀,
      List.getElem?_cons_succ, List.getElem?_cons_zero, hC, ↓reduceIte]
  · unfold outN
    simp only [D8.output, matRow, auxRow, physRow, Option.getD_some, undart_dart, if_neg he₀,
      List.getElem?_cons_succ, List.getElem?_cons_zero, hC, ↓reduceIte, mul_zero]
    exact statusAvg_zero _

/-- With no pin of edge `e ∉ Q_z`, the node entry `B_z(q,e)` vanishes. -/
theorem Bmat_remote_zero {q₀ e₀ : D8.Dart x}
    (he₀ : e₀ ∉ SC.Cover.incTags x.P.GS (D8.zVD (D8.slot x w i n) z))
    (hex : ¬ ∃ γ ∈ D8.terminals x (D6.Grid L p x) (D8.slot x w i n) sdef,
      D8.occEdgeD (D8.slot x w i n) γ = e₀) :
    SCCube.Bmat (fun _ : Unit => P7.altAgy.nodeField L p x (D8.slot x w i n) sdef η.1.1 g z) ()
      q₀ e₀ (D8.cube L p x η) = 0 := by
  have hB := P7.altAgy.Bmat_nodeField_eq L p x hd hK hb hcut sdef he η.1.1 g hz q₀ e₀
    (D8.cube L p x η)
  simp only [if_neg he₀, if_neg hex] at hB
  rw [hB]
  exact statusAvg_zero _

end Nodes

end CritFPTAS.CA1V2J.P7K.S6.F6
end
