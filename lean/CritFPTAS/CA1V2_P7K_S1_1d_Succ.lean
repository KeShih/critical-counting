import CritFPTAS.CA1V2_P7K_S1_1d_Cut

/-!
# CA-1 v2, P7K, Step 1, piece 1d: the natural cut on the D8 slot trees (S-cut, rows)

cover.md:56. A directional short row on the successor slot whose main leg follows the backbone
far enough relative to the first mark `h` after it has `P7.gapProbe … (some h) = 0`, in the
shortened and in the unshortened layout (`atGap_zero`, `gapProbe_zero`), hence a vanishing class
(`vanishes_succ`, via `S1.vanishes_of_firstMark`). The tree part is `Cut.k4C_zero`/`Cut.z4K_zero`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1.D1
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 D8
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SCCutsPre (Cut IsCut IsBal)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Arms and natural runs -/

theorem mapM_id_eq {α : Type*} : ∀ {os : List (Option α)} {vs : List α},
    os.mapM id = some vs → os = vs.map some
  | [], vs, h => by simp at h; subst h; rfl
  | none :: os, vs, h => by simp at h
  | some a :: os, vs, h => by
    cases hm : os.mapM id with
    | none => simp [List.mapM_cons, hm] at h
    | some bs =>
      simp [List.mapM_cons, hm] at h
      subst h
      rw [mapM_id_eq hm]
      rfl

theorem armOf_some {V : Type*} {n : ℕ} {u : V} {lab : SC.Proj.Pos n → Option V}
    {z : SC.Proj.Pos n} {A : List V} (h : SCShort.armOf u lab z = some A) :
    A.length = z.length + 2 ∧ ∀ k ≤ z.length, A[k + 1]? = lab (z.take k) := by
  unfold SCShort.armOf at h
  dsimp only at h
  cases hm : ((List.range (z.length + 1)).map fun k => lab (z.take k)).mapM id with
  | none => rw [hm] at h; cases h
  | some vs =>
    rw [hm] at h
    cases h
    have he := mapM_id_eq hm
    have hlen : vs.length = z.length + 1 := by
      have := congrArg List.length he
      simp at this
      omega
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    have h1 := congrArg (fun l => l[k]?) he
    simp only [List.getElem?_map, List.getElem?_range (by omega : k < z.length + 1),
      Option.map_some] at h1
    simp only [List.getElem?_cons_succ]
    cases hv : vs[k]? with
    | none => rw [hv] at h1; cases h1
    | some y => rw [hv] at h1; exact (Option.some.inj h1).symm

theorem natRun_get {V : Type*} [DecidableEq V] (v : ℕ → V) (N : ℕ) :
    ∀ (j : ℕ) (A : List V) (s : ℕ), 1 ≤ s → s ≤ SC.Phi.Filter.natRun v N j A →
      A[s]? = some (v (j + s))
  | j, a :: b :: rest, s, h1, h2 => by
    unfold SC.Phi.Filter.natRun at h2
    split_ifs at h2 with hc
    · by_cases hs : s = 1
      · subst hs; simp [hc.1]
      · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        have := natRun_get v N (j + 1) (b :: rest) s' (by omega) (by omega)
        simp only [List.getElem?_cons_succ]
        rw [this]
        congr 2
        omega
    · omega
  | j, [], s, h1, h2 => by simp [SC.Phi.Filter.natRun] at h2; omega
  | j, [a], s, h1, h2 => by simp [SC.Phi.Filter.natRun] at h2; omega

theorem natRun_le_length {V : Type*} [DecidableEq V] (v : ℕ → V) (N : ℕ) :
    ∀ (j : ℕ) (A : List V), SC.Phi.Filter.natRun v N j A + 1 ≤ A.length ∨ A = []
  | j, a :: b :: rest => by
    unfold SC.Phi.Filter.natRun
    split_ifs
    · rcases natRun_le_length v N (j + 1) (b :: rest) with h | h
      · left; simp only [List.length_cons] at h ⊢; omega
      · cases h
    · left; simp
  | j, [] => Or.inr rfl
  | j, [a] => Or.inl (by simp [SC.Phi.Filter.natRun])

/-! ## 2. Positions following the natural chain -/

section Chain
variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem lab_child_inj {x0 : V} {pre : Option V} {c : Cut V (d - 1 + 1)}
    (hcut : IsCut G (d - 1 + 1) x0 pre c) {p : SC.Proj.Pos (d - 1)} {i i' : Fin (d - 1 + 1)} {y : V}
    (h1 : CompT11.layLab c (p ++ [i]) = some y) (h2 : CompT11.layLab c (p ++ [i']) = some y) :
    i = i' := by
  obtain ⟨γ1, hγ1, hw1, hl1⟩ := CompT11.layLab_word_t11 c hcut.root_mem h1
  obtain ⟨γ2, hγ2, hw2, hl2⟩ := CompT11.layLab_word_t11 c hcut.root_mem h2
  obtain ⟨α1, s1, hwa1, rfl⟩ := P7.altAgy.wordOf_dropLast (by simp) hw1
  obtain ⟨α2, s2, hwa2, rfl⟩ := P7.altAgy.wordOf_dropLast (by simp) hw2
  rw [List.dropLast_concat] at hwa1 hwa2
  obtain rfl : α1 = α2 := Option.some.inj (hwa1.symm.trans hwa2)
  obtain rfl : s1 = s2 := hcut.kids_inj α1 s1 s2 hγ1 hγ2 (hl1.trans hl2.symm)
  have := CompT11.wordOf_inj_t11 c [] _ _ _ hw1 hw2
  exact List.singleton_injective (List.append_cancel_left this)

theorem take_eq_chain {x0 : V} {pre : Option V} {c : Cut V (d - 1 + 1)}
    (hcut : IsCut G (d - 1 + 1) x0 pre c) (v : ℕ → V) (j : ℕ) {z : SC.Proj.Pos (d - 1)} :
    ∀ k, k ≤ z.length → (∀ m < k, CompT11.layLab c (z.take (m + 1)) = some (v (j + 2 + m))) →
      z.take k = D8.chain c v j k
  | 0, _, _ => by simp [D8.chain]
  | k + 1, hk, hlab => by
    have ih := take_eq_chain hcut v j k (by omega) (fun m hm => hlab m (by omega))
    have hz : z.take (k + 1) = z.take k ++ [z[k]'(by omega)] :=
      (List.take_succ_eq_append_getElem (by omega))
    have hl := hlab k (by omega)
    rw [hz, ih] at hl
    rw [hz, ih]
    show _ = D8.chain c v j k ++ [D8.nextIdx c (v (j + 2 + k)) (D8.chain c v j k)]
    congr 2
    unfold D8.nextIdx
    have hsome : ((List.finRange (d - 1 + 1)).find? fun i =>
        decide (CompT11.layLab c (D8.chain c v j k ++ [i]) = some (v (j + 2 + k)))).isSome :=
      List.find?_isSome.mpr ⟨z[k]'(by omega), List.mem_finRange _, decide_eq_true hl⟩
    obtain ⟨i0, hi0⟩ := Option.isSome_iff_exists.mp hsome
    have hspec := List.find?_some hi0
    simp only [decide_eq_true_eq] at hspec
    rw [hi0, Option.getD_some]
    exact (lab_child_inj hcut hspec hl).symm

end Chain

/-! ## 3. The slot trees of D8 -/

section Slot
variable {d : ℕ} (x : Instc d) (w : Word d x.t)

/-- The successor slot of a live path leads to the next backbone vertex. -/
theorem succ_slot (hw : (x.P.bareRun w).isSome) {j : ℕ} (hj : j < x.t) :
    D4.slotRoot x w j (AH.N.RD8S.slotL (letterAt w ⟨j, hj⟩)) = some (D6.vertex x w (j + 1)) := by
  have hp : (x.P.bareRun (SCB25.wordPref w (j+1) hj)).isSome :=
    SCStatic.Tr.bareRun_wpre_isSome x.P w hw (j+1) hj
  obtain ⟨bs,hb⟩ := Option.isSome_iff_exists.mp hp
  have he := hb
  rw [SCB25.wordPref_succ, x.P.bareRun_ext] at he
  obtain ⟨bs₀,hb₀,hs⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨v,hv,hvS,_,rfl⟩ := x.P.bdc_step hs
  have hpred : D6.previous x w j = bs₀.pred := by
    cases j with
    | zero =>
      rw [SCB25.wordPref_zero] at hb₀
      cases hb₀
      rfl
    | succ j =>
      rw [SCB25.wordPref_succ, x.P.bareRun_ext] at hb₀
      obtain ⟨bs₁,hb₁,hs₁⟩ := Option.bind_eq_some_iff.mp hb₀
      obtain ⟨_,_,_,_,rfl⟩ := x.P.bdc_step hs₁
      rw [D6.previous,if_neg (Nat.succ_ne_zero j)]
      change some (D6.vertex x w j) = some bs₁.cur
      rw [D6.vertex,SCB25.bareVtx,dif_pos (by omega),hb₁]
  have hcur : D6.vertex x w j = bs₀.cur := by
    simp only [D6.vertex,SCB25.bareVtx,dif_pos hj.le,hb₀]
  have hnext : D6.vertex x w (j + 1) = v := by
    simp only [D6.vertex,SCB25.bareVtx,dif_pos (show j+1 ≤ x.t from hj),hb]
  have hprev' : (if j = 0 then none else some (SCB25.bareVtx x.P w (j - 1))) = bs₀.pred := by
    rw [← hpred]; rfl
  unfold D4.slotRoot
  dsimp only
  rw [hprev', show SCB25.bareVtx x.P w j = bs₀.cur from hcur]
  simp only [AH.N.RD8S.slotL]
  rw [hv, hnext]
  simp [hvS]

theorem succ_adj (hw : (x.P.bareRun w).isSome) {j : ℕ} (hj : j < x.t) :
    x.P.GS.Adj (D6.vertex x w j) (D6.vertex x w (j + 1)) := by
  have h := (SCLevelsN1518.bbOf_isBackbone x.P w hw).1 j hj
  rw [D6.vertex_eq x w hw]
  exact h

/-- In the degenerate cases the slot tree has no interior. -/
theorem slot_nodes_empty (hd : 2 ≤ d) (i : D6.Index d x.t) {j : ℕ} {s : Fin d}
    (hphys : D6.physical x w i = some (j, s)) {n : ℕ}
    (hdeg : D6.weight x w i (some (j, s)) = 1 ∨ n = 0) :
    SC.Proj.nodes (D8.T0D (D8.slot x w i n)) = ∅ := by
  have hS : (D8.slot x w i n).c.S = ∅ := by
    have hDc : (D8.slot x w i n).c =
        D8.cutC x.P (SCLevels.truncCut (D6.cut x w i (some (j, s))) n) := by
      simp [D8.slot, hphys]
    rw [hDc]
    apply P7.altAgy.cutC_S_empty x hd
    rcases hdeg with h1 | h0
    · have : (D6.cut x w i (some (j, s))).S = ∅ := by
        unfold D6.cut
        simp only [h1, if_true]
        rfl
      simp [SCLevels.truncCut, this]
    · subst h0
      simp [SCLevels.truncCut]
  unfold D8.T0D CompT11.layT
  generalize (D8.slot x w i n).c.S.sup List.length + 1 = f
  cases f with
  | zero => rfl
  | succ f =>
    simp only [CompT11.treeOf, hS, Finset.notMem_empty, if_false]
    rfl

end Slot

/-! ## 4. The coefficient, the output and `atGap` -/

section Row
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem heat_zero (K : PhiConst2) (D : D8.SlotD x.V d) (s : D8.Deform d) (pins : D8.Mask d)
    (σ : Finset x.V) (h : ℕ) (z : SC.Proj.Pos (d - 1)) (hL : 1 ≤ K.Lblk)
    (hbal : PTree.Balanced 4 (D8.T0D D))
    (hf : Follows K.Lblk K.bblk K.Bbuf K.omegaK4 h D.J z) (pm : D8.Dart x → Bool) :
    D8.heat x K D s pins σ (some h) z pm = 0 := by
  unfold D8.heat
  cases s with
  | none =>
    dsimp only
    rw [z4KOrig_zero hL hbal hf, zero_mul]
  | some sv =>
    obtain ⟨sp, v⟩ := sv
    dsimp only
    rw [z4K_zero hL hbal hf, zero_mul]

theorem output_zero (η : Ω L p x) (r : RowD) (D : D8.SlotD x.V d) (pins : D8.Mask d)
    (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool) (R : (D8.Dart x → Bool) → ℂ)
    (hR : ∀ pm', R pm' = 0) : D8.output L p x η r D pins z pm R = 0 := by
  have hfield : ∀ q (u : D8.Dart x → ℝ),
      @SCCube.k8Field (D8.Dart x) _ D8.ordVV
        (SC.Cover.incTags x.P.GS (D8.zVD D z)) (fun _ => (0 : ℂ))
        (D8.WqT (D6.Grid L p x) (D8.zVD D z)
          ((pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)))
        (D8.fqT (D8.zVD D z)) q u = 0 := by
    intro q u
    unfold SCCube.k8Field
    split_ifs <;> simp
  have hB : ∀ q e (u : D8.Dart x → ℝ),
      SCCube.Bmat (fun _ : Unit => fun q u =>
        @SCCube.k8Field (D8.Dart x) _ D8.ordVV
          (SC.Cover.incTags x.P.GS (D8.zVD D z)) (fun _ => (0 : ℂ))
          (D8.WqT (D6.Grid L p x) (D8.zVD D z)
            ((pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)))
          (D8.fqT (D8.zVD D z)) q u) () q e u = 0 := by
    intro q e u
    unfold SCCube.Bmat SCCube.pderiv
    simp only [hfield]
    simp
  unfold D8.output
  dsimp only
  cases hch : r.ch <;> dsimp only
  · rw [hR pm]; unfold SCCube.k8Rt; simp
  · rw [hR pm, hB, mul_zero]
  · split_ifs
    · rw [hR pm, hB, mul_zero]
    · rw [hR, hR, sub_zero, hfield, mul_zero, mul_zero]
    · rw [mul_zero]


theorem natural_of_arm {D : D8.SlotD x.V d} {z : SC.Proj.Pos (d - 1)} {A : List x.V} {j : ℕ}
    (hA : SCShort.armOf D.u (CompT11.layLab D.c) z = some A) {l : List ℕ}
    (hl : A.map ConcreteC.vEnc = l) :
    D4.natural x w j l = SC.Phi.Filter.natRun (D6.vertex x w) x.t j A := by
  unfold D4.natural
  rw [← hl, List.map_map]
  have : (ConcreteC.vDec x.P ∘ ConcreteC.vEnc) = (id : x.V → x.V) := by
    funext y; exact ConcreteC.vDec_vEnc x.P y
  rw [this, List.map_id]

/-- One node of `atGap` on the successor slot: the output vanishes. -/
theorem atGap_node_zero (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome) (η : Ω L p x)
    (i : D6.Index d x.t) {j : ℕ} {s : Fin d} (hphys : D6.physical x w i = some (j, s))
    (hj : j < x.t) (hroot : D4.slotRoot x w j s = some (D6.vertex x w (j + 1)))
    (hL : 1 ≤ (D6.Grid L p x).Lblk) (r : RowD) (e : D8.Deform d) (h n : ℕ)
    (hnat : la (D6.Grid L p x).Lblk (lamK (D6.Grid L p x).omegaK4 h (D6.Grid L p x).Bbuf) = 0 ∨
      depthM (D6.Grid L p x).Lblk (D6.Grid L p x).bblk (D6.Grid L p x).Bbuf
        (D6.Grid L p x).omegaK4 h + 1 ≤ D4.natural x w j (D4.mainLeg r))
    (z : SC.Proj.Pos (d - 1))
    (hz : z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) e))
    (harm : D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r)) (pm : D8.Dart x → Bool)
    (σ : Finset x.V) :
    D8.output L p x η r (D8.slot x w i n) (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e) z pm
      (D8.heat x (D6.Grid L p x) (D8.slot x w i n) e
        (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e) σ (some h) z) = 0 := by
  have hzT : z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w i n)) := by
    cases e with
    | none => exact hz
    | some sv => exact (P7.altAgy.allPos_shortAt_sub _ _ _).1 hz
  by_cases hdeg : D6.weight x w i (some (j, s)) = 1 ∨ n = 0
  · rw [slot_nodes_empty x w hd i hphys hdeg] at hzT
    simp at hzT
  push_neg at hdeg
  obtain ⟨hDu, hcut, hbalc, hbal, hreal⟩ :=
    P7.altAgy.slot_geom x w hd i hphys hroot (succ_adj x w hw hj) hdeg.1 (n := n) (by omega)
  unfold D8.arm at harm
  obtain ⟨A, hA, hAeq⟩ := Option.map_eq_some_iff.mp harm
  apply output_zero
  intro pm'
  apply heat_zero x _ _ e _ _ h z hL hbal _ pm'
  rcases hnat with h0 | hnat
  · exact Or.inl h0
  · right
    rw [natural_of_arm x w hA hAeq] at hnat
    obtain ⟨hlenA, hgetA⟩ := armOf_some hA
    have hle : SC.Phi.Filter.natRun (D6.vertex x w) x.t j A + 1 ≤ A.length :=
      (natRun_le_length (D6.vertex x w) x.t j A).resolve_right
        (by intro h0; rw [h0] at hlenA; simp at hlenA)
    have hzlen : depthM (D6.Grid L p x).Lblk (D6.Grid L p x).bblk (D6.Grid L p x).Bbuf
        (D6.Grid L p x).omegaK4 h ≤ z.length := by omega
    refine ⟨?_, hzlen⟩
    have hJ : (D8.slot x w i n).J = fun k => D8.nextIdx (D8.slot x w i n).c
        (D6.vertex x w (j + 2 + k)) (D8.chain (D8.slot x w i n).c (D6.vertex x w) j k) := by
      simp [D8.slot, hphys]
    rw [hJ, ← P7.altAgy.chain_eq_chainPath]
    refine take_eq_chain hcut (D6.vertex x w) j _ hzlen ?_
    intro m hm
    have h1 := hgetA (m + 1) (by omega)
    have h2 := natRun_get (D6.vertex x w) x.t j A (m + 2) (by omega) (by omega)
    rw [h1] at h2
    rw [h2]
    congr 2
    omega

/-- **The coefficient at a finite stop on the successor slot vanishes** (both layouts). -/
theorem atGap_zero (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome) (η : Ω L p x)
    (i : D6.Index d x.t) {j : ℕ} {s : Fin d} (hphys : D6.physical x w i = some (j, s))
    (hj : j < x.t) (hroot : D4.slotRoot x w j s = some (D6.vertex x w (j + 1)))
    (hL : 1 ≤ (D6.Grid L p x).Lblk) (r : RowD) (e : D8.Deform d) (h : ℕ)
    (hnat : la (D6.Grid L p x).Lblk (lamK (D6.Grid L p x).omegaK4 h (D6.Grid L p x).Bbuf) = 0 ∨
      depthM (D6.Grid L p x).Lblk (D6.Grid L p x).bblk (D6.Grid L p x).Bbuf
        (D6.Grid L p x).omegaK4 h + 1 ≤ D4.natural x w j (D4.mainLeg r)) :
    P7.atGap L p x w η i r e (some h) = 0 := by
  unfold P7.atGap
  dsimp only
  refine Finset.sum_eq_zero fun z hz => ?_
  split_ifs with harm
  · exact atGap_node_zero L p x w hd hw η i hphys hj hroot hL r e h _ hnat z hz harm _ _
  · rfl

theorem gapProbe_zero (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome) (η : Ω L p x)
    (I : IRec2 d) (i : D6.Index d x.t) {j : ℕ} {s : Fin d} (hphys : D6.physical x w i = some (j, s))
    (hj : j < x.t) (hroot : D4.slotRoot x w j s = some (D6.vertex x w (j + 1)))
    (hL : 1 ≤ (D6.Grid L p x).Lblk) (wd : ℕ) (r : RowD) (Dl : D8.Labels x) (v : ℂ) (h : ℕ)
    (hnat : la (D6.Grid L p x).Lblk (lamK (D6.Grid L p x).omegaK4 h (D6.Grid L p x).Bbuf) = 0 ∨
      depthM (D6.Grid L p x).Lblk (D6.Grid L p x).bblk (D6.Grid L p x).Bbuf
        (D6.Grid L p x).omegaK4 h + 1 ≤ D4.natural x w j (D4.mainLeg r)) :
    P7.gapProbe L p x w η I i wd r Dl v (some h) = 0 := by
  unfold P7.gapProbe
  dsimp only
  refine Finset.sum_eq_zero fun B _ => ?_
  rw [atGap_zero L p x w hd hw η i hphys hj hroot hL r _ h hnat, mul_zero]

/-- The arithmetic of the cut: a run longer than `h − D − 1` passes the depth `M(h)`. -/
theorem follows_arith {L b Bbuf Dc nat h : ℕ} {ω : ℝ} (hL : 1 ≤ L) (hω : 0 ≤ ω)
    (hconst : 4 * (L + b + 2) + Dc + 1 ≤ 4 * Bbuf + 4) (hh : h ≤ nat + Dc + 1) :
    la L (lamK ω h Bbuf) = 0 ∨ depthM L b Bbuf ω h + 1 ≤ nat := by
  by_cases h0 : la L (lamK ω h Bbuf) = 0
  · exact Or.inl h0
  right
  have hlam : 1 ≤ lamK ω h Bbuf := by
    by_contra hlt
    push_neg at hlt
    apply h0
    unfold la
    have hneg : (lamK ω h Bbuf - 1) / (L : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by exact_mod_cast hL)
    rw [Nat.floor_eq_zero.mpr (by linarith), mul_zero]
  have hsp := (la_spec hL hlam).1
  have hlk : lamK ω h Bbuf ≤ (h : ℝ) - 4 * Bbuf - 4 := by
    unfold lamK
    have : 0 ≤ ω * (h : ℝ) := mul_nonneg hω (Nat.cast_nonneg _)
    nlinarith
  have hc : (4 * (L + b + 2) + Dc + 1 : ℝ) ≤ 4 * Bbuf + 4 := by exact_mod_cast hconst
  have hh' : (h : ℝ) ≤ nat + Dc + 1 := by exact_mod_cast hh
  have : ((la L (lamK ω h Bbuf) + 4 * (L + b + 2) + 1 : ℕ) : ℝ) ≤ nat := by
    push_cast
    linarith
  unfold depthM
  exact_mod_cast this

theorem firstGap_le {pos n g : ℕ} {M : Finset ℕ} (hg1 : 1 ≤ g) (hgn : g ≤ n)
    (hm : pos + g ∈ M) : SC.KID.firstGap pos n M ≤ g := by
  unfold SC.KID.firstGap
  have hmem : g ∈ (Finset.Icc 1 n).filter fun g => pos + g ∈ M :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, hgn⟩, hm⟩
  rw [dif_pos ⟨g, hmem⟩]
  exact Finset.min'_le _ _ hmem

/-- **A directional short row on the successor slot with a long natural main leg, before a mark
within `natural + Dc + 1`, has a vanishing class** (cover.md:56). -/
theorem vanishes_succ (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome) {Dc : ℕ}
    (hL : 1 ≤ (D6.Grid L p x).Lblk) (hω : 0 ≤ (D6.Grid L p x).omegaK4)
    (hconst : 4 * ((D6.Grid L p x).Lblk + (D6.Grid L p x).bblk + 2) + Dc + 1 ≤
      4 * (D6.Grid L p x).Bbuf + 4)
    {c : List (Part d x.t)} {a k : ℕ} {P : Part d x.t} {q : D4.Inc d}
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q)
    (hsh : D4.short q.1 = true) (hnm : q.2.nm = none) (hjt : q.1.pos < x.t)
    (hsucc : q.1.slot = some (AH.N.RD8S.slotL (letterAt w ⟨q.1.pos, hjt⟩)).val)
    {m : ℕ} (hm : m ∈ marksOf x w c) (hmi : q.1.pos < m) (hmt : m ≤ x.t)
    (hnat : m ≤ q.1.pos + D4.natural x w q.1.pos (D4.mainLeg q.1) + Dc + 1) :
    Vanishes L p x w c a k := by
  refine vanishes_of_firstMark hd hP hq hsh hnm ?_
  intro s hs η i hi
  obtain ⟨hphys, -⟩ := physical_index (w := w) hnm hs hi
  have hss : s = AH.N.RD8S.slotL (letterAt w ⟨q.1.pos, hjt⟩) :=
    Fin.ext (Option.some.inj (hs.symm.trans hsucc))
  have hroot : D4.slotRoot x w q.1.pos s = some (D6.vertex x w (q.1.pos + 1)) := by
    rw [hss]; exact succ_slot x w hw hjt
  have hsuc : D8.successor x w (er q.1) = true := by
    have h1 : AH.slotChron w q.1.pos = some (AH.N.RD8S.slotL (letterAt w ⟨q.1.pos, hjt⟩)) := by
      unfold AH.slotChron; rw [dif_pos hjt]; rfl
    show decide ((AH.slotChron w q.1.pos).map Fin.val = q.1.slot) = true
    rw [h1, hsucc]
    simp
  rw [if_pos hsuc]
  have hgle := firstGap_le (pos := q.1.pos) (n := x.t - q.1.pos) (g := m - q.1.pos) (M := marksOf x w c)
    (by omega) (by omega) (by rw [show q.1.pos + (m - q.1.pos) = m by omega]; exact hm)
  unfold SC.KID.kAtFirstMark
  have hpos : (er q.1).pos = q.1.pos := rfl
  rw [hpos, if_pos (le_trans hgle (by omega))]
  refine gapProbe_zero L p x w hd hw η P.recd i hphys hjt hroot hL q.2.wd (er q.1) _ 1 _ ?_
  exact follows_arith hL hω hconst (by
    have : D4.mainLeg (er q.1) = D4.mainLeg q.1 := rfl
    rw [this]; omega)

end Row

end CritFPTAS.CA1V2J.P7K.S1.D1
end
