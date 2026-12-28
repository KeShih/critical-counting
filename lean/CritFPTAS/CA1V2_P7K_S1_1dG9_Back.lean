import CritFPTAS.CA1V2_P7_alt_agy_FilterGeom

/-!
# CA-1 v2, P7K, Step 1, piece 1d, (G9) branch: the slope bound for a backward ordinary pivot

For `P7K.Piece1dG9` (CA1V2_P7K_S1_1d.lean:272; shortening.md:32–34). `P7.altAgy.g9_of_stoppedProb`
(CA1V2_P7_alt_agy_FilterGeom.lean:714) proves the slope bound `FG9s S₉ K₉ m t` for a site of a
retained trajectory with a nonzero stop law, given a direction hypothesis (`hdir`): an off-backbone
slot, or the (K4) data of the actual finite gap on the successor slot. When the tested ordinary
pivot `o` lies *behind* the issuer (`o < j`) a natural reduced walk is impossible (it would end at
`v_o` with `o < j` on the forward backbone), so the gap in `SCShort.g9_slope`'s
`ReachedRootGeom` is a free parameter: `g9_back` takes it large and needs no direction data,
also at the last position `j = x.t` (no successor slot).

Reused (exact names): `SCShort.g9_slope`, `P7.altAgy.{exists_thOK_of_stoppedProb_ne_zero,
stopRootsOK_stopped, witness_of_isWitness, arm_props_node, allPos_shortAt_sub, allPos_sub_mx,
nonreg_subtree_mx_le, layoutAux_regular_sub, node_of_sub_mn, isRegOf_mem_layoutT0, slot_geom,
slotRoot_adj, promAt_false, geodesic_isGeoMap, stoppedFn_eq_true_iff}` and the private
`z1W_le_single`, `z1W_nonneg`, `tree_prefix_edist_le`, `weight_lt_th_of_isRegOf` of
CA1V2_P7_alt_agy_FilterGeom (the proof is that of `g9_of_stoppedProb` with `offBackbone := False`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1.G9
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 D8
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SCCutsPre (Cut IsCut IsBal)
open CritFPTAS.CA1V2J.P7.altAgy
open private P7.altAgy.z1W_le_single P7.altAgy.z1W_nonneg P7.altAgy.tree_prefix_edist_le
  P7.altAgy.weight_lt_th_of_isRegOf from CritFPTAS.CA1V2_P7_alt_agy_FilterGeom

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

theorem initNatRunAux_le {V : Type*} [DecidableEq V] (v : ℕ → V) :
    ∀ (i : ℕ) (A : List V), SCShort.initNatRunAux v i A ≤ A.length
  | _, [] => by simp [SCShort.initNatRunAux]
  | i, a :: A => by
    unfold SCShort.initNatRunAux
    have := initNatRunAux_le v (i + 1) A
    split_ifs <;> simp; omega

theorem initNatRun_le {V : Type*} [DecidableEq V] (v : ℕ → V) (i : ℕ) (A : List V) :
    SCShort.initNatRun v i A ≤ A.length - 1 := by
  unfold SCShort.initNatRun
  have := initNatRunAux_le v i A
  omega

open scoped Classical in
/-- **(G9) slope bound for a backward ordinary pivot** (`o < j`, any `j ≤ x.t`): as
`P7.altAgy.g9_of_stoppedProb` but without direction data. -/
theorem g9_back (hd : 2 ≤ d)
    (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (hK : (D6.Grid L p x).Ok) (hdec : 0 < D8.decay L ∧ D8.decay L < 1)
    (hw : x.P.live w)
    (req : D8.Request x) (hpath : req.path = w)
    {j : ℕ} {s₀ : Fin d} {u₀ : x.V}
    (hj : j ≤ x.t) (hpos : req.inc.1.pos = j)
    (hphys : D6.physical x w req.idx = some (j, s₀))
    (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hwt : D6.weight x w req.idx (some (j, s₀)) ≠ 1)
    (hrho : 1 ≤ req.inc.1.rho)
    {D_em : D8.Labels x} {B : D8.Mask d}
    (hB : B ⊆ D8.roots L x req)
    (hprob : D8.stoppedProb L x req D_em B ≠ 0)
    {o : ℕ} (ho_lt : o < j)
    (hreach_o : D8.possible L x req →
      ∃ b : Fin 2, (D6.vertex x w o, b) ∈ D_em ∧
        Nat.pair (ConcreteC.vEnc (D6.vertex x w o)) b.val ∉ D8.exempt x req)
    {s : SC.Proj.Pos (d - 1)} {ws : x.V}
    (hs_all : s ∈ SCShort.allPos (D8.layout x (D6.Grid L p x) (D8.tree x req)
      (if D8.possible L x req then
        some (D8.stopped L x req B, 1) else none)))
    (hslab : CompT11.layLab (D8.tree x req).c s = some ws)
    {m_arm : ℕ}
    (hdist : ∃ ds : ℕ, x.P.GS.edist ws (D6.vertex x w o) = (ds : ℕ∞) ∧
      ds ≤ m_arm + L.block.Dc) :
    SC.Phi.Filter.FGeom.FG9s L.block.S9 L.block.K9 m_arm (s.length + 1) := by
  classical
  let K := D6.Grid L p x
  have hL : 1 ≤ K.Lblk := hK.2.1
  have ho : o ≤ x.t := by omega
  have ho_ne : o ≠ j := by omega
  have hadj : x.P.GS.Adj (D6.vertex x w j) u₀ := slotRoot_adj x w hw hj hroot
  have htree_eq : D8.tree x req = D8.slot x w req.idx req.inc.1.rho := by
    unfold D8.tree; rw [hpath]
  obtain ⟨hDu, hcut, hbalC, hbal, hreal⟩ :=
    htree_eq ▸ slot_geom x w hd req.idx hphys hroot hadj hwt hrho
  let T0 := T0D (D8.tree x req)
  let R := CompT11.mkRealize (hDu ▸ hreal)
  let sp : SC.Proj.Pos (d - 1) → Bool :=
    if D8.possible L x req then D8.stopped L x req B else fun _ => false
  have hstop_ok : SCShort.StopRootsOK K.Lblk K.bblk T0 sp := by
    unfold sp; split_ifs
    · exact stopRootsOK_stopped L x req B
    · intro r hr; cases hr
  have hlay_eq : D8.layout x K (D8.tree x req)
      (if D8.possible L x req then some (D8.stopped L x req B, 1) else none) =
      SC.Proj.shortAt K.bblk T0 sp := by
    by_cases hp : D8.possible L x req <;>
      simp [T0, sp, hp, D8.layout, CompT11.shortAt_false_t11]
  have hs_short : s ∈ SCShort.allPos (SC.Proj.shortAt K.bblk T0 sp) := hlay_eq ▸ hs_all
  have hs_T0 : s ∈ SCShort.allPos T0 := by
    have hsub := allPos_shortAt_sub K.bblk sp T0
    rcases mem_union.mp hs_short with hn | hl
    · exact mem_union_left _ (hsub.1 hn)
    · exact hsub.2 hl
  let θ : SC.Proj.Pos (d - 1) → ℝ :=
    if D8.possible L x req then (fun z => if z ∈ B then 1 / 2 else 1) else fun _ => 1
  have hTh : SCShort.ThOK θ := by
    unfold θ; split_ifs
    · exact (exists_thOK_of_stoppedProb_ne_zero L p x hK req D_em hB hprob).1
    · intro _; constructor <;> norm_num
  have hW_lt : ∀ v', SC.Proj.isRegOf K.Lblk K.bblk T0 sp v' = true →
      SCShort.z1W d K.Blast (D8.decay L) T0 {o} (fun _ => 1)
        (SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R) v' < θ v' := by
    intro v' hv'
    by_cases hposs : D8.possible L x req
    · have hth_spec := exists_thOK_of_stoppedProb_ne_zero L p x hK req D_em hB hprob
      let W_D : SC.Proj.Pos (d - 1) → ℝ := fun z => ∑ a ∈ D_em, D8.massAt L x req z a
      have hsp_eq : sp = SCShort.stoppedFn K.Lblk K.bblk T0 W_D θ := by
        simp only [sp, θ, if_pos hposs]
        exact hth_spec.2.2.symm
      rw [hsp_eq] at hv'
      have hWD_lt : W_D v' < θ v' := P7.altAgy.weight_lt_th_of_isRegOf hv'
      obtain ⟨b, hb_mem, hb_nexp⟩ := hreach_o hposs
      have hmass_le : D8.massAt L x req v' (D6.vertex x w o, b) ≤ W_D v' := by
        refine Finset.single_le_sum (fun a _ => ?_) hb_mem
        unfold D8.massAt; split_ifs
        · exact le_rfl
        · exact P7.altAgy.z1W_nonneg v'
      have hmass_eq : D8.massAt L x req v' (D6.vertex x w o, b) =
          SCShort.z1W d K.Blast (D8.decay L) T0 {0} (fun _ => 1)
            (fun y _ => D8.witness L x req y (D6.vertex x w o)) v' := by
        unfold D8.massAt; rw [if_neg hb_nexp]; rfl
      have hwit_le : SCShort.z1W d K.Blast (D8.decay L) T0 {o} (fun _ => 1)
          (SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R) v' ≤
          SCShort.z1W d K.Blast (D8.decay L) T0 {0} (fun _ => 1)
            (fun y _ => D8.witness L x req y (D6.vertex x w o)) v' :=
        P7.altAgy.z1W_le_single fun y _ hwit =>
          witness_of_isWitness L x w hw hpath hj ho hpos hDu R rfl hwit
      linarith
    · have hzero : SCShort.z1W d K.Blast (D8.decay L) T0 {o} (fun _ => 1)
          (SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R) v' = 0 := by
        unfold SCShort.z1W
        have hsum0 : ∑ y ∈ SCShort.subPos T0 v', ∑ o' ∈ ({o} : Finset ℕ),
            (if SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R y o' then
              ((1 : ℕ) : ℝ) * (d : ℝ) ^ (-(1 - D8.decay L) * ((y.length - v'.length : ℕ) : ℝ))
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          simp only [Finset.sum_singleton]
          rw [if_neg]; intro hwit
          have hw' := witness_of_isWitness L x w hw hpath hj ho hpos hDu R rfl hwit
          exact hposs ⟨y, hwit.1, o, mem_range.mpr (Nat.lt_succ_of_le ho),
            by rw [hpath]; exact hw'⟩
        rw [hsum0, mul_zero]
      simp only [θ, if_neg hposs]
      linarith
  have hex_k : ∃ m : ℕ, s.length < (m + 1) * K.Lblk ∨
      SC.Proj.isRegOf K.Lblk K.bblk T0 sp (s.take (m * K.Lblk)) = false :=
    ⟨s.length, Or.inl (by nlinarith)⟩
  set k := Nat.find hex_k with hk_def
  have hk_spec : s.length < (k + 1) * K.Lblk ∨
      SC.Proj.isRegOf K.Lblk K.bblk T0 sp (s.take (k * K.Lblk)) = false := Nat.find_spec hex_k
  have hk_min : ∀ m < k, (m + 1) * K.Lblk ≤ s.length ∧
      SC.Proj.isRegOf K.Lblk K.bblk T0 sp (s.take (m * K.Lblk)) = true := by
    intro m hm
    have hnot := Nat.find_min hex_k hm
    push Not at hnot
    exact ⟨hnot.1, by cases h1 : SC.Proj.isRegOf K.Lblk K.bblk T0 sp (s.take (m * K.Lblk)) <;> simp_all⟩
  have hk_mul_le : k * K.Lblk ≤ s.length := by
    cases hk_eq : k with
    | zero => simp
    | succ k' => exact (hk_min k' (by omega)).1
  set y := s.take (k * K.Lblk) with hy_def
  have hy_pref : y <+: s := List.take_prefix _ s
  have hy_len : y.length = k * K.Lblk := List.length_take_of_le hk_mul_le
  have hy_reg_anc : ∀ m < k, SC.Proj.isRegOf K.Lblk K.bblk T0 sp (y.take (m * K.Lblk)) = true := by
    intro m hm
    have htk : y.take (m * K.Lblk) = s.take (m * K.Lblk) := by
      rw [hy_def, List.take_take, Nat.min_eq_left (by nlinarith)]
    rw [htk]; exact (hk_min m hm).2
  have hdiff_le : s.length - y.length ≤ K.Blast + 1 := by
    have hBlast_ge : Probe2Layout.Blast K.Lblk K.bblk ≤ K.Blast := hK.2.2.1
    rcases hk_spec with hlt | hnr
    · have hL_le : K.Lblk ≤ Probe2Layout.Blast K.Lblk K.bblk := by
        unfold Probe2Layout.Blast; omega
      have hmul : (k + 1) * K.Lblk = k * K.Lblk + K.Lblk := by ring
      rw [hy_len]; omega
    · have hs_act : s ∈ SCShort.allPos (SC.Proj.actT K.bblk T0 sp (fun _ => false)) := by
        simpa [SC.Proj.actT, promAt_false] using hs_short
      have hsplit : y ++ s.drop (k * K.Lblk) = s := List.take_append_drop _ s
      obtain ⟨sub, hsub, hdrop_le⟩ := allPos_sub_mx (hsplit.symm ▸ hs_act)
      have hmx := nonreg_subtree_mx_le hL hbal hstop_ok ⟨k, hy_len, hy_reg_anc⟩ hnr hsub
      have hdl : (s.drop (k * K.Lblk)).length = s.length - y.length := by
        rw [List.length_drop, hy_len]
      omega
  have hy_nd : y ∈ SC.Proj.nodes T0 := by
    cases hk_eq : k with
    | zero =>
      rw [hy_def, hk_eq, Nat.zero_mul, List.take_zero]
      unfold T0 T0D CompT11.layT
      have hrt : ([] : List (Fin (d - 1 + 1 + 1))) ∈ (D8.tree x req).c.S := hcut.root_mem
      simp only [CompT11.treeOf, hrt, ↓reduceIte]
      exact CompT11.nil_mem_nodes_node_t11 _
    | succ k' =>
      have hreg_prev := hy_reg_anc k' (by omega)
      obtain ⟨sprev, hsprev, hmn⟩ := layoutAux_regular_sub (isRegOf_mem_layoutT0 hreg_prev)
      have htk_drop : y = y.take (k' * K.Lblk) ++ y.drop (k' * K.Lblk) := (List.take_append_drop _ _).symm
      rw [htk_drop]
      refine node_of_sub_mn hsprev ?_
      rw [List.length_drop, hy_len, hk_eq]
      have hsub_eq : (k' + 1) * K.Lblk - k' * K.Lblk = K.Lblk := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      omega
  obtain ⟨wy, hwy⟩ := Option.isSome_iff_exists.mp (R.node_some y hy_nd)
  obtain ⟨ds, hds_eq, hds_le⟩ := hdist
  have hreach_ws : x.P.GS.Reachable ws (D6.vertex x w o) :=
    SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [hds_eq]; exact ENat.natCast_ne_top ds)
  have hed_yw : x.P.GS.edist wy ws ≤ ((s.length - y.length : ℕ) : ℕ∞) :=
    P7.altAgy.tree_prefix_edist_le R hs_T0 hy_pref hslab hwy
  have hreach_yw : x.P.GS.Reachable wy ws :=
    SimpleGraph.edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed_yw)
  have hreach_wy : x.P.GS.Reachable wy (D6.vertex x w o) := hreach_yw.trans hreach_ws
  have hed_tri : x.P.GS.edist wy (D6.vertex x w o) ≤
      x.P.GS.edist ws (D6.vertex x w o) + ((s.length - y.length : ℕ) : ℕ∞) := by
    calc x.P.GS.edist wy (D6.vertex x w o)
        ≤ x.P.GS.edist wy ws + x.P.GS.edist ws (D6.vertex x w o) := SimpleGraph.edist_triangle
      _ ≤ ((s.length - y.length : ℕ) : ℕ∞) + x.P.GS.edist ws (D6.vertex x w o) := add_le_add hed_yw le_rfl
      _ = x.P.GS.edist ws (D6.vertex x w o) + ((s.length - y.length : ℕ) : ℕ∞) := add_comm _ _
  -- the free gap: no natural reduced walk ends at a backward pivot
  let g0 : ℕ := 2 * (s.length + 4 * K.Bbuf + 10)
  have hω4 : K.omegaK4 < 1 / 4 := hK.param.lt_quarter
  have hgen : SCShort.GenuineSiteGeom x.P.GS (D6.vertex x w) (D8.geodesic x)
      K.Lblk K.bblk K.Blast K.Bbuf K.deltaZ1 K.omegaK4 j o T0 R {o} (fun _ => 1)
      θ (D8.decay L) s ws g0 False := by
    refine ⟨⟨y, wy, hy_pref, hdiff_le, hslab, hwy, hreach_ws, hreach_wy, hed_tri, ?_⟩⟩
    by_cases hy0 : y = []
    · exact Or.inl hy0
    · right
      have hk_pos : 1 ≤ k := by
        cases hk_eq : k with
        | zero => exfalso; apply hy0; rw [hy_def, hk_eq, Nat.zero_mul, List.take_zero]
        | succ _ => omega
      let v' := y.take ((k - 1) * K.Lblk)
      have hv'_reg : SC.Proj.isRegOf K.Lblk K.bblk T0 sp v' = true :=
        hy_reg_anc (k - 1) (by omega)
      have hv'_mem : v' ∈ SCShort.regRootsT0 K.Lblk K.bblk T0 := by
        unfold SCShort.regRootsT0
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v', PieceKind.regular),
          List.mem_filter.mpr ⟨isRegOf_mem_layoutT0 hv'_reg, by simp⟩, rfl⟩)
      have hv'_len : v'.length = (k - 1) * K.Lblk :=
        List.length_take_of_le (by rw [hy_len]; exact Nat.mul_le_mul_right _ (by omega))
      have hv'_diff : y.length - v'.length = K.Lblk := by
        rw [hy_len, hv'_len]
        cases hk_eq : k with
        | zero => omega
        | succ k' => simp [Nat.add_mul]
      obtain ⟨arm, harm_eq, hwalk, hnd, hhd, halen, h1eq, hlast, _, hne_prev, hne_next⟩ :=
        arm_props_node x w hw hj hroot (hDu ▸ hcut) (hDu ▸ hreal) hy_nd
      have hW_lt' : SCShort.z1W (d - 1 + 1) K.Blast (D8.decay L) T0 {o} (fun _ => 1)
          (SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R) v' < θ v' := by
        rw [show d - 1 + 1 = d by omega]; exact hW_lt v' hv'_reg
      have hy_le : y.length ≤ s.length := hy_pref.length_le
      have hnat := initNatRun_le (D6.vertex x w) j arm
      refine ⟨mem_singleton_self o, ho_ne, mem_union_left _ hy_nd, hy0,
        ⟨v', hv'_mem, List.take_prefix _ y, hv'_diff, hW_lt'⟩,
        ⟨arm, harm_eq, hwalk, hnd, hhd, halen, hne_prev, hlast.trans hwy, hreach_wy,
          fun hoff => hoff.elim, fun _ hjo => absurd hjo (by omega), fun _ => ?_⟩⟩
      have h1 : (SCShort.initNatRun (D6.vertex x w) j arm : ℝ) ≤ (s.length : ℝ) + 1 := by
        have : SCShort.initNatRun (D6.vertex x w) j arm ≤ s.length + 1 := by omega
        exact_mod_cast this
      have h2 : ((g0 : ℕ) : ℝ) = 2 * ((s.length : ℝ) + 4 * K.Bbuf + 10) := by
        simp only [g0]; push_cast; ring
      rw [h2]
      have hB0 : (0 : ℝ) ≤ K.Bbuf := Nat.cast_nonneg _
      have hs0 : (0 : ℝ) ≤ s.length := Nat.cast_nonneg _
      nlinarith
  have hg9 := SCShort.g9_slope (d - 1) K hK (by omega) (D8.decay L) hdec.1 hdec.2
    x.P.GS (D6.vertex x w) (D8.geodesic x) (geodesic_isGeoMap x) j o T0 R {o} (fun _ => 1)
    θ hTh (fun _ _ => ⟨le_rfl, Nat.le_succ 1⟩) s ws g0 m_arm False hgen ⟨ds, hds_eq, hds_le⟩
  exact hg9.2.1

end CritFPTAS.CA1V2J.P7K.S1.G9
end
