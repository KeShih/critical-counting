import CritFPTAS.CA1V2_P7K_S4_c_Other

/-!
# CA-1 v2, P7K, Step 4 (piece 4c, physical half: the stopped scalars)

cover.md:30 (declared sets, item 4): "For a nonempty preceding stretch use a **separate** set with
no demand. Include the backbone from its first issuer through its last mark `j`, and all simple
side routes of length at most `D₀` from those sites strictly before `j` … Indeed in the computation
of `U` the block arguments off the natural chain leave it before the stop, with a fixed
displacement … All other true pins are on the redraw."

A stopped scalar of a stretch link `(i, j₂)` (`D4.stopped`, CA1V2_D4.lean:349) is evaluated on the
forward tree at the departure `v_{i+1}` (`departure_root`) by `D8.link` (CA1V2_D8.lean:249): the
pre-shortening (K4) scalar `SC.Proj.k4U` (agy `k4U_spin_local`, CA1V2_P7_alt_agy_TreeLoc.lean:734)
or the (Z4) scalar `SCShort.z4U` (`z4U_spin_local`, the same chain argument with the (Z4)
predictions as inputs, `chain_block_labels`). Both read the spins only on `strSet D₀ v i j₂` and
at the pins of the actual trees, which avoid an active site. An uncovered site avoids every
stretch set (`stretch_strSet`), so the stopped scalars do not read `σ_y` (`stop_link`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4c
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open ConcreteC (vEnc vDec)
open P7K.S4 (rowValue flipTo Uncov decls PreOf PairCtx)
open private P7.altAgy.walk_of_prefix_nodes P7.altAgy.node_of_sub_mn
  from CritFPTAS.CA1V2_P7_alt_agy_TreeLoc

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Chain
variable (x : Instc d) (w : Word d x.t)

/-- On a live path the departure slot of a pivot reaches the next backbone vertex
(agy `bareVtx_succ_slot_eq`, CA1V2_P7_alt_agy_Filters.lean:148). -/
theorem departure_slots (hw : x.P.live w) {j : ℕ} (hjlt : j < x.t) :
    x.P.slots (D6.vertex x w j) (if j = 0 then none else some (D6.vertex x w (j - 1)))
      (AH.N.RD8S.slotL (letterAt w ⟨j, hjlt⟩)) = some (D6.vertex x w (j + 1)) := by
  have hbare : (x.P.bareRun w).isSome := (SC.KID.bare_path_simple x.P w).1 hw
  obtain ⟨bs, hbs0⟩ := Option.isSome_iff_exists.mp (SCStatic.Tr.bareRun_wpre_isSome x.P w hbare j (by omega))
  obtain ⟨bs1, hbs10⟩ := Option.isSome_iff_exists.mp (SCStatic.Tr.bareRun_wpre_isSome x.P w hbare (j + 1) (by omega))
  have hbs : x.P.bareRun (SCB25.wordPref w j (by omega)) = some bs := hbs0
  have hbs1 : x.P.bareRun (SCB25.wordPref w (j + 1) (by omega)) = some bs1 := hbs10
  have hcur : bs.cur = D6.vertex x w j := by
    simp [D6.vertex, SCB25.bareVtx, show j ≤ x.t by omega, hbs]
  have hpred : bs.pred = (if j = 0 then none else some (D6.vertex x w (j - 1))) := by
    cases j with
    | zero =>
      simp [DirectedProblem.bareRun] at hbs
      cases hbs; simp
    | succ j' =>
      obtain ⟨bp, hbp0⟩ := Option.isSome_iff_exists.mp (SCStatic.Tr.bareRun_wpre_isSome x.P w hbare j' (by omega))
      have hbp : x.P.bareRun (SCB25.wordPref w j' (by omega)) = some bp := hbp0
      have hstep : x.P.bareRun (SCB25.wordPref w (j' + 1) (by omega)) = some bs := hbs
      rw [SCB25.wordPref_succ, x.P.bareRun_ext, hbp, Option.bind_some] at hstep
      obtain ⟨_, _, _, _, rfl⟩ := x.P.bdc_step hstep
      simp [D6.vertex, SCB25.bareVtx, show j' ≤ x.t by omega, hbp]
  have hstep1 : x.P.bareRun (SCB25.wordPref w (j + 1) (by omega)) = some bs1 := hbs1
  rw [SCB25.wordPref_succ, x.P.bareRun_ext, hbs, Option.bind_some] at hstep1
  obtain ⟨u, hu, _, _, rfl⟩ := x.P.bdc_step hstep1
  have hu_eq : u = D6.vertex x w (j + 1) := by
    have h1' : x.P.bareRun (SCB25.wordPref w (j + 1) (by omega)) =
        some { visited := insert u bs.visited, cur := u, pred := some bs.cur } := hbs1
    simp [D6.vertex, SCB25.bareVtx, show j + 1 ≤ x.t by omega, h1']
  rw [← hcur, ← hpred, ← hu_eq]
  exact hu

/-- The root of the departure slot. -/
theorem departure_root (hw : x.P.live w) {j : ℕ} (hjlt : j < x.t) :
    D4.slotRoot x w j (AH.N.RD8S.slotL (letterAt w ⟨j, hjlt⟩)) = some (D6.vertex x w (j + 1)) := by
  have hbare := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
  have hS : D6.vertex x w (j + 1) ∈ x.P.S := hbare.1 (j + 1) (by omega)
  unfold D4.slotRoot
  have h := departure_slots x w hw hjlt
  simp only [D6.vertex] at h hS
  simp [h, hS]

/-- **The block chain of a switch** (the geometric core of agy `k4U_spin_local`): the chain to the
switch site `a` follows the backbone, and every block position on it has a label outside
`strSet D₀ v i₁ j₂` (or is the chain itself). -/
theorem chain_block_labels {L0 b0 Bbuf Dc i₁ j j₂ : ℕ} {ω : ℝ}
    (hL : 1 ≤ L0) (hb : 2 ≤ b0) (hDc : L0 + 1 ≤ Dc) (hω : 0 ≤ ω)
    (hij : i₁ ≤ j) (hjj₂ : j < j₂) (hj₂ : j₂ ≤ x.t)
    (hw : x.P.live w)
    {c : SCCutsPre.Cut x.V (d - 1 + 1)}
    (hcut : SCCutsPre.IsCut x.P.GS (d - 1 + 1) (D6.vertex x w (j + 1)) (some (D6.vertex x w j)) c)
    (hreal : CompT11.IsRealize x.P.GS (D6.vertex x w j) (CompT11.layT c) (CompT11.layLab c))
    {sp st : SC.Proj.Pos (d - 1) → Bool}
    (hstop : SCShort.StopRootsOK L0 b0 (CompT11.layT c) sp)
    {y : x.V}
    (hy_not_str : y ∉ SC.Cover.strSet x.P.GS (Dc - 1) (D6.vertex x w) i₁ j₂) :
    let v := D6.vertex x w
    let D : D8.SlotD x.V d := ⟨v j, c, fun k => D8.nextIdx c (v (j + 2 + k)) (D8.chain c v j k)⟩
    let isReg := SC.Proj.isRegOf L0 b0 (D8.T0D D) sp
    SC.Phi.K4.k4case2 L0 b0 Bbuf ω (j₂ - j) (D8.T0D D) D.J (fun q => sp q = true) = .c →
    let a := SC.Proj.k4a L0 Bbuf ω (j₂ - j) D.J
    ∃ m, 1 ≤ m ∧ a.length = m * L0 ∧ a.length + 1 < j₂ - j ∧
      (∀ k < m, isReg (a.take (k * L0)) = true) ∧
      (∀ t ≤ a.length, CompT11.layLab c (a.take t) = some (v (j + 1 + t))) ∧
      (∀ k < m, ∀ γ : SC.Proj.Pos (d - 1), γ.length = L0 →
        CompT11.layLab c (a.take (k * L0) ++ γ) ≠ some y) := by
  intro v D isReg hcase a
  have hbp := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
  have hadj_v : ∀ k < x.t, x.P.GS.Adj (v k) (v (k + 1)) := hbp.2.1
  have hinj_v : ∀ a b, a ≤ x.t → b ≤ x.t → v a = v b → a = b := hbp.2.2.1
  have hcp_len : ∀ (J : ℕ → Fin (d - 1 + 1)) (k : ℕ), (SC.Phi.K4.chainPath J k).length = k :=
    fun _ _ => by simp [SC.Phi.K4.chainPath]
  have hv_mem_str : ∀ k, i₁ ≤ k → k ≤ j₂ → v k ∈ SC.Cover.strSet x.P.GS (Dc - 1) v i₁ j₂ := by
    intro k hk1 hk2
    unfold SC.Cover.strSet
    refine mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, ?_, rfl⟩))
    rw [List.mem_range'_1]; omega
  have hy_ne_v : ∀ k, i₁ ≤ k → k ≤ j₂ → y ≠ v k := fun k hk1 hk2 heq =>
    hy_not_str (heq ▸ hv_mem_str k hk1 hk2)
  have hreach : SC.Proj.Reach L0 isReg a := SC.Proj.k4c_reach hL hcase
  obtain ⟨m, hm1, halen, hregm⟩ := hreach
  have hla_pos : 1 ≤ Probe2Layout.la L0 (Probe2Layout.lamK ω (j₂ - j) Bbuf) := by
    have : a.length = Probe2Layout.la L0 (Probe2Layout.lamK ω (j₂ - j) Bbuf) := hcp_len _ _
    rw [← this, halen]; nlinarith
  have hlam_ge1 : 1 ≤ Probe2Layout.lamK ω (j₂ - j) Bbuf := by
    by_contra hlt; push Not at hlt
    have hdiv : (Probe2Layout.lamK ω (j₂ - j) Bbuf - 1) / (L0 : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hfl : ⌊(Probe2Layout.lamK ω (j₂ - j) Bbuf - 1) / (L0 : ℝ)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (by linarith)
    unfold Probe2Layout.la at hla_pos; rw [hfl, mul_zero] at hla_pos; omega
  have hla_lt : a.length + 1 < j₂ - j := by
    have h1 := (Probe2Layout.la_spec hL hlam_ge1).1
    have h2 : Probe2Layout.lamK ω (j₂ - j) Bbuf ≤ ((j₂ - j : ℕ) : ℝ) - 4 := by
      unfold Probe2Layout.lamK
      have h3 : (1 - ω) * ((j₂ - j : ℕ) : ℝ) ≤ ((j₂ - j : ℕ) : ℝ) := by
        nlinarith [(Nat.cast_nonneg (j₂ - j) : (0 : ℝ) ≤ (j₂ - j : ℕ))]
      have h4 : (0 : ℝ) ≤ 4 * (Bbuf : ℝ) := by positivity
      linarith
    have h3 : a.length = Probe2Layout.la L0 (Probe2Layout.lamK ω (j₂ - j) Bbuf) := hcp_len _ _
    rw [← h3] at h1
    have h4 : ((a.length + 1 : ℕ) : ℝ) < ((j₂ - j : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h4
  have hpieces : SC.Proj.PiecesOK L0 (SC.Proj.actT b0 (D8.T0D D) sp st) isReg :=
    P7.altAgy.piecesOK_of_stopRootsOK hL hb (D8.T0D D) sp st hstop
  have hnodes_sub : SC.Proj.nodes (SC.Proj.actT b0 (D8.T0D D) sp st) ⊆ SC.Proj.nodes (D8.T0D D) :=
    (P7.altAgy.nodes_promAt_sub _ _).trans (P7.altAgy.allPos_shortAt_sub b0 sp (D8.T0D D)).1
  have hblk_node : ∀ k < m, ∀ u : SC.Proj.Pos (d - 1), u.length ≤ L0 →
      a.take (k * L0) ++ u ∈ SC.Proj.nodes (D8.T0D D) := by
    intro k hk u hu
    obtain ⟨s, hs, hmn⟩ := hpieces (a.take (k * L0)) (hregm k hk)
    exact hnodes_sub (P7.altAgy.node_of_sub_mn hs (by omega))
  have ha_take_chain : ∀ t ≤ a.length, a.take t = D8.chain c v j t := by
    intro t ht
    change (SC.Phi.K4.chainPath D.J (Probe2Layout.la L0 (Probe2Layout.lamK ω (j₂ - j) Bbuf))).take t = _
    rw [← P7.altAgy.chain_eq_chainPath]
    have ht' : t ≤ Probe2Layout.la L0 (Probe2Layout.lamK ω (j₂ - j) Bbuf) := by
      have : a.length = Probe2Layout.la L0 (Probe2Layout.lamK ω (j₂ - j) Bbuf) := hcp_len _ _
      omega
    have hpref : ∀ l1 l2, l1 ≤ l2 → (D8.chain c v j l2).take l1 = D8.chain c v j l1 := by
      intro l1 l2 h12
      induction l2 with
      | zero =>
        have : l1 = 0 := by omega
        subst this; rfl
      | succ l2 ih2 =>
        by_cases heq : l1 = l2 + 1
        · subst heq
          have hll : (D8.chain c v j (l2 + 1)).length = l2 + 1 := by
            rw [P7.altAgy.chain_eq_chainPath]; exact hcp_len _ _
          exact List.take_of_length_le (by rw [hll])
        · have hll : (D8.chain c v j l2).length = l2 := by
            rw [P7.altAgy.chain_eq_chainPath]; exact hcp_len _ _
          simp only [D8.chain]
          rw [List.take_append_of_le_length (by omega), ih2 (by omega)]
    exact hpref t _ ht'
  have hchain_nodes : ∀ t < a.length, D8.chain c v j t ∈ SC.Proj.nodes (D8.T0D D) := by
    intro t ht
    rw [← ha_take_chain t (by omega)]
    have hqm : t / L0 < m := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← halen]; exact ht)
    have hsplit : a.take t = a.take (t / L0 * L0) ++ (a.take t).drop (t / L0 * L0) := by
      have hle : t / L0 * L0 ≤ t := Nat.div_mul_le_self t L0
      conv_lhs => rw [← List.take_append_drop (t / L0 * L0) (a.take t)]
      rw [List.take_take, Nat.min_eq_left hle]
    rw [hsplit]
    refine hblk_node (t / L0) hqm _ ?_
    rw [List.length_drop, List.length_take_of_le (by omega)]
    have := Nat.lt_div_mul_add (a := t) (b := L0) (by omega)
    omega
  have hchain_lab : ∀ t ≤ a.length, CompT11.layLab c (D8.chain c v j t) = some (v (j + 1 + t)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      cases t with
      | zero =>
        simp only [D8.chain, Nat.add_zero, CompT11.layLab, CompT11.wordOf, Option.map_some]
        exact congrArg some hcut.root_lab
      | succ t' =>
        have hcur := ih t' (by omega) (by omega)
        have hnd := hchain_nodes t' (by omega)
        have hadj_n : x.P.GS.Adj (v (j + 1 + t')) (v (j + 2 + t')) := by
          have := hadj_v (j + 1 + t') (by omega)
          rwa [show j + 1 + t' + 1 = j + 2 + t' by omega] at this
        have hch_child : ∃ idx, CompT11.layLab c (D8.chain c v j t' ++ [idx]) = some (v (j + 2 + t')) := by
          rcases hreal.2.2.2 (D8.chain c v j t') hnd (v (j + 1 + t')) (v (j + 2 + t')) hcur hadj_n with
            heq_u | ⟨hne_ch, hpar_lab⟩ | hex
          · exfalso; have := hinj_v (j + 2 + t') j (by omega) (by omega) heq_u; omega
          · exfalso
            cases t' with
            | zero => exact hne_ch rfl
            | succ t'' =>
              have hdl : (D8.chain c v j (t'' + 1)).dropLast = D8.chain c v j t'' := by simp [D8.chain]
              rw [hdl, ih t'' (by omega) (by omega)] at hpar_lab
              have := hinj_v (j + 1 + t'') (j + 2 + (t'' + 1)) (by omega) (by omega) (Option.some.inj hpar_lab)
              omega
          · exact hex
        obtain ⟨idx, hidx⟩ := hch_child
        have hsome : ((List.finRange (d - 1 + 1)).find?
            fun k => decide (CompT11.layLab c (D8.chain c v j t' ++ [k]) = some (v (j + 2 + t')))).isSome :=
          List.find?_isSome.mpr ⟨idx, List.mem_finRange idx, decide_eq_true hidx⟩
        obtain ⟨idx', hidx'⟩ := Option.isSome_iff_exists.mp hsome
        have hspec : CompT11.layLab c (D8.chain c v j t' ++ [idx']) = some (v (j + 2 + t')) :=
          of_decide_eq_true (by simpa using List.find?_some hidx')
        simp only [D8.chain, D8.nextIdx, hidx', Option.getD_some]
        simpa [show j + 1 + (t' + 1) = j + 2 + t' by omega] using hspec
  have ha_take_lab : ∀ t ≤ a.length, CompT11.layLab c (a.take t) = some (v (j + 1 + t)) := fun t ht => by
    rw [ha_take_chain t ht]; exact hchain_lab t ht
  refine ⟨m, hm1, halen, hla_lt, hregm, ha_take_lab, ?_⟩
  intro k hk γ hγlen hlab_y
  have hk1_le : (k + 1) * L0 ≤ a.length := by rw [halen]; exact Nat.mul_le_mul_right L0 hk
  have hk_le : k * L0 ≤ a.length := by
    have : k * L0 ≤ (k + 1) * L0 := Nat.mul_le_mul_right L0 (Nat.le_succ k); omega
  have hk_add_L : (k + 1) * L0 = k * L0 + L0 := Nat.succ_mul k L0
  have hnd_q : a.take (k * L0) ++ γ ∈ SC.Proj.nodes (D8.T0D D) := hblk_node k hk γ (by omega)
  by_cases hpref_a : a.take (k * L0) ++ γ = a.take ((k + 1) * L0)
  · rw [hpref_a, ha_take_lab ((k + 1) * L0) hk1_le] at hlab_y
    exact hy_ne_v (j + 1 + (k + 1) * L0) (by omega) (by omega) (Option.some.inj hlab_y).symm
  · have hex_diff : ∃ (t : ℕ) (ht : t < L0), γ[t]'(by omega) ≠ a[k * L0 + t]'(by omega) := by
      by_contra hall; push Not at hall
      apply hpref_a
      apply List.ext_getElem
      · rw [List.length_append, List.length_take_of_le hk_le,
            List.length_take_of_le hk1_le, hγlen, hk_add_L]
      · intro idx h1 h2
        rw [List.getElem_take]
        have htk_len : (a.take (k * L0)).length = k * L0 := List.length_take_of_le hk_le
        by_cases hlt : idx < k * L0
        · rw [List.getElem_append_left (by omega), List.getElem_take]
        · rw [List.getElem_append_right (by omega)]
          simp only [htk_len]
          have hdiff_lt : idx - k * L0 < L0 := by
            rw [List.length_take_of_le hk1_le, hk_add_L] at h2; omega
          have := hall (idx - k * L0) hdiff_lt
          simpa [Nat.add_sub_of_le (by omega : k * L0 ≤ idx)] using this
    classical
    let t := Nat.find hex_diff
    have ht_spec := Nat.find_spec hex_diff
    have ht_lt : t < L0 := ht_spec.1
    have ht_ne : γ[t]'(by omega) ≠ a[k * L0 + t]'(by omega) := ht_spec.2
    have ht_min : ∀ (s' : ℕ) (hs' : s' < t), γ[s']'(by omega) = a[k * L0 + s']'(by omega) := by
      intro s' hs'
      by_contra hne'
      exact Nat.find_min hex_diff hs' ⟨by omega, hne'⟩
    have hpref_eq : a.take (k * L0) ++ γ.take t = a.take (k * L0 + t) := by
      apply List.ext_getElem
      · rw [List.length_append, List.length_take_of_le hk_le,
            List.length_take_of_le (by omega), List.length_take_of_le (by omega)]
      · intro idx h1 h2
        rw [List.getElem_take]
        have htk_len : (a.take (k * L0)).length = k * L0 := List.length_take_of_le hk_le
        by_cases hlt : idx < k * L0
        · rw [List.getElem_append_left (by omega), List.getElem_take]
        · rw [List.getElem_append_right (by omega), List.getElem_take]
          simp only [htk_len]
          have := ht_min (idx - k * L0) (by rw [List.length_take_of_le (by omega)] at h2; omega)
          simpa [Nat.add_sub_of_le (by omega : k * L0 ≤ idx)] using this
    set p₀ := a.take (k * L0 + t) with hp₀_def
    set u₀ := γ.drop t with hu₀_def
    have hq_split : a.take (k * L0) ++ γ = p₀ ++ u₀ := by
      rw [← hpref_eq, List.append_assoc, List.take_append_drop]
    have hp₀_lab : CompT11.layLab c p₀ = some (v (j + 1 + (k * L0 + t))) :=
      ha_take_lab (k * L0 + t) (by omega)
    have hnd_pu : p₀ ++ u₀ ∈ SC.Proj.nodes (D8.T0D D) := hq_split ▸ hnd_q
    have hvq_pu : CompT11.layLab c (p₀ ++ u₀) = some y := hq_split ▸ hlab_y
    obtain ⟨pw, hpw_path, hpw_len, _, hpw_v1⟩ :=
      P7.altAgy.walk_of_prefix_nodes x hcut hreal hnd_pu hp₀_lab hvq_pu
    have hu₀_cons : u₀ = γ[t]'(by omega) :: γ.drop (t + 1) := by
      rw [hu₀_def, List.drop_eq_getElem_cons (by omega)]
    have hlen_u₀ : u₀.length = L0 - t := by rw [hu₀_def, List.length_drop, hγlen]
    have hv1_lab : CompT11.layLab c (p₀ ++ [γ[t]'(by omega)]) = some (pw.getVert 1) :=
      hpw_v1 (γ[t]'(by omega)) (γ.drop (t + 1)) hu₀_cons
    have hp1_nd : p₀ ++ [γ[t]'(by omega)] ∈ SC.Proj.nodes (D8.T0D D) :=
      P7.altAgy.nodes_of_prefix ⟨γ.drop (t + 1), by rw [List.append_assoc, List.singleton_append, ← hu₀_cons]⟩ hnd_pu
    have hne_fwd : pw.getVert 1 ≠ v (j + 1 + (k * L0 + t) + 1) := by
      intro heq
      have ha_step : a.take (k * L0 + t + 1) = p₀ ++ [a[k * L0 + t]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have ha_step_nd : p₀ ++ [a[k * L0 + t]'(by omega)] ∈ SC.Proj.nodes (D8.T0D D) := by
        rw [← ha_step]
        have hsp1 : a.take (k * L0 + t + 1) = a.take (k * L0) ++ (a.take (k * L0 + t + 1)).drop (k * L0) := by
          conv_lhs => rw [← List.take_append_drop (k * L0) (a.take (k * L0 + t + 1))]
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [hsp1]; exact hblk_node k hk _ (by rw [List.length_drop, List.length_take_of_le (by omega)]; omega)
      have ha_step_lab : CompT11.layLab c (p₀ ++ [a[k * L0 + t]'(by omega)]) =
          some (v (j + 1 + (k * L0 + t) + 1)) := by
        rw [← ha_step]; simpa [Nat.add_assoc] using ha_take_lab (k * L0 + t + 1) (by omega)
      have hinj_eq := (P7.altAgy.layLab_inj_nodes hcut).1 hp1_nd ha_step_nd
        (hv1_lab.trans ((congrArg some heq).trans ha_step_lab.symm))
      exact ht_ne (List.singleton_injective (List.append_cancel_left hinj_eq))
    have hne_bwd : pw.getVert 1 ≠ v (j + 1 + (k * L0 + t) - 1) := by
      intro heq
      by_cases hkt0 : k * L0 + t = 0
      · have hv1_eq : CompT11.layLab c (p₀ ++ [γ[t]'(by omega)]) = some (v j) := by
          rw [hv1_lab, heq, hkt0]; simp
        exact (P7.altAgy.layLab_inj_nodes hcut).2 _ hp1_nd hv1_eq
      · have hpref_prev : a.take (k * L0 + t - 1) <+: p₀ := by
          refine ⟨p₀.drop (k * L0 + t - 1), ?_⟩
          conv_rhs => rw [← List.take_append_drop (k * L0 + t - 1) p₀]
          rw [hp₀_def, List.take_take, Nat.min_eq_left (by omega)]
        have hprev_nd : a.take (k * L0 + t - 1) ∈ SC.Proj.nodes (D8.T0D D) :=
          P7.altAgy.nodes_of_prefix hpref_prev (P7.altAgy.nodes_of_prefix (List.prefix_append p₀ u₀) hnd_pu)
        have hprev_lab : CompT11.layLab c (a.take (k * L0 + t - 1)) = some (v (j + 1 + (k * L0 + t) - 1)) := by
          simpa [show j + 1 + (k * L0 + t - 1) = j + 1 + (k * L0 + t) - 1 by omega] using
            ha_take_lab (k * L0 + t - 1) (by omega)
        have hinj_eq := (P7.altAgy.layLab_inj_nodes hcut).1 hp1_nd hprev_nd
          (hv1_lab.trans ((congrArg some heq).trans hprev_lab.symm))
        have hlen_eq := congrArg List.length hinj_eq
        simp only [List.length_append, List.length_singleton, hp₀_def,
          List.length_take_of_le (by omega : k * L0 + t ≤ a.length),
          List.length_take_of_le (by omega : k * L0 + t - 1 ≤ a.length)] at hlen_eq
        omega
    apply hy_not_str
    unfold SC.Cover.strSet
    refine mem_union_right _ (mem_biUnion.mpr ⟨j + 1 + (k * L0 + t),
      mem_Ico.mpr ⟨by omega, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
    exact ⟨pw, hpw_path, by omega, fun _ => ⟨hne_fwd, Or.inr hne_bwd⟩⟩

end Chain

/-! ## The (Z4) stopped scalar -/

section Z4U
variable {n : ℕ} (L b : ℕ) (T0 : Probe2Layout.PTree n) (sp st : SC.Proj.Pos n → Bool)

/-- The (Z4) transfer product along the block chain of `a` reads the incoming parents and shells
of the chain blocks only. -/
theorem z4expQ_chain (a : SC.Proj.Pos n) {σ σ' : SC.Proj.Pos n → Bool}
    (h1 : ∀ γ ∈ SC.Proj.leaves (SC.Proj.actT b T0 sp st), σ γ = σ' γ)
    (h2 : ∀ γ ∈ SC.Proj.leaves (SC.Proj.promAt T0 st), σ γ = σ' γ)
    (ov : Option (SC.Proj.Pos n × ℝ)) (σu : Bool) (w : ℂ)
    (hblk : ∀ k, (k + 1) * L ≤ a.length → SC.Proj.isRegOf L b T0 sp (a.take (k * L)) = true →
      SC.Proj.parS σu σ (a.take (k * L)) = SC.Proj.parS σu σ' (a.take (k * L)) ∧
        ∀ γ : SC.Proj.Pos n, γ.length = L → σ (a.take (k * L) ++ γ) = σ' (a.take (k * L) ++ γ)) :
    ∀ (f k : ℕ), k * L ≤ a.length →
      SCShort.z4expQ L b T0 sp st ov σu σ w f (a.take (k * L)) a =
        SCShort.z4expQ L b T0 sp st ov σu σ' w f (a.take (k * L)) a := by
  intro f
  induction f with
  | zero => intro k _; rfl
  | succ f ih =>
    intro k hk
    unfold SCShort.z4expQ
    split_ifs with heq hcond
    · rfl
    · obtain ⟨-, hreg, hlen⟩ := hcond
      rw [List.length_take_of_le hk] at hlen ⊢
      have hk1 : (k + 1) * L ≤ a.length := by rw [Nat.succ_mul]; exact hlen
      obtain ⟨hp, hσ⟩ := hblk k hk1 hreg
      apply congrArg₂ (· * ·)
      · exact z4bA_local L b T0 sp st h1 h2 ov σu w hp hσ _
      · have := ih (k + 1) hk1
        rwa [Nat.succ_mul] at this
    · rfl

end Z4U

section Z4USpin
variable (x : Instc d) (w : Word d x.t)

/-- **Spin locality of the (Z4) stopped scalar** `SCShort.z4U` (shortening.md:70) on the forward
tree at the departure: as agy `k4U_spin_local`, with both pin sets of the (Z4) predictions. -/
theorem z4U_spin_local {L0 b0 Bbuf Dc i₁ j j₂ : ℕ} {ω : ℝ}
    (hL : 1 ≤ L0) (hb : 2 ≤ b0) (hDc : L0 + 1 ≤ Dc) (hω : 0 ≤ ω)
    (hij : i₁ ≤ j) (hjj₂ : j < j₂) (hj₂ : j₂ ≤ x.t)
    (hw : x.P.live w)
    {c : SCCutsPre.Cut x.V (d - 1 + 1)}
    (hcut : SCCutsPre.IsCut x.P.GS (d - 1 + 1) (D6.vertex x w (j + 1)) (some (D6.vertex x w j)) c)
    (hreal : CompT11.IsRealize x.P.GS (D6.vertex x w j) (CompT11.layT c) (CompT11.layLab c))
    {sp st : SC.Proj.Pos (d - 1) → Bool}
    (hstop : SCShort.StopRootsOK L0 b0 (CompT11.layT c) sp)
    {y : x.V}
    (hy_not_str : y ∉ SC.Cover.strSet x.P.GS (Dc - 1) (D6.vertex x w) i₁ j₂)
    (hleaf1 : ∀ γ ∈ SC.Proj.leaves (SC.Proj.actT b0 (CompT11.layT c) sp st),
      CompT11.layLab c γ ≠ some y)
    (hleaf2 : ∀ γ ∈ SC.Proj.leaves (SC.Proj.promAt (CompT11.layT c) st),
      CompT11.layLab c γ ≠ some y)
    (σ : Finset x.V) (v' : ℂ) :
    let v := D6.vertex x w
    let D : D8.SlotD x.V d := ⟨v j, c, fun k => D8.nextIdx c (v (j + 2 + k)) (D8.chain c v j k)⟩
    SCShort.z4U L0 b0 Bbuf ω (j₂ - j) (D8.T0D D) D.J sp st
        (decide (D.u ∈ insert y σ)) (D8.sigTD D (insert y σ)) v' =
      SCShort.z4U L0 b0 Bbuf ω (j₂ - j) (D8.T0D D) D.J sp st
        (decide (D.u ∈ σ)) (D8.sigTD D σ) v' := by
  intro v D
  have hv_mem_str : ∀ k, i₁ ≤ k → k ≤ j₂ → v k ∈ SC.Cover.strSet x.P.GS (Dc - 1) v i₁ j₂ := by
    intro k hk1 hk2
    unfold SC.Cover.strSet
    refine mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, ?_, rfl⟩))
    rw [List.mem_range'_1]; omega
  have hy_ne_v : ∀ k, i₁ ≤ k → k ≤ j₂ → y ≠ v k := fun k hk1 hk2 heq =>
    hy_not_str (heq ▸ hv_mem_str k hk1 hk2)
  have hsig : ∀ {γ}, CompT11.layLab c γ ≠ some y →
      D8.sigTD D (insert y σ) γ = D8.sigTD D σ γ := fun h => sigTD_insert x σ (D := D) h
  have hDu : decide (D.u ∈ insert y σ) = decide (D.u ∈ σ) := by
    have hne : D.u ≠ y := (hy_ne_v j hij (by omega)).symm
    simp [Finset.mem_insert, hne]
  have hz4f : ∀ ov, SCShort.z4f L0 b0 (D8.T0D D) sp st ov (D8.sigTD D (insert y σ)) v' =
      SCShort.z4f L0 b0 (D8.T0D D) sp st ov (D8.sigTD D σ) v' := fun ov =>
    z4f_local L0 b0 (D8.T0D D) sp st (fun γ hγ => hsig (hleaf1 γ hγ))
      (fun γ hγ => hsig (hleaf2 γ hγ)) ov v'
  have hroot : CompT11.layLab c [] = some (v (j + 1)) := by
    simp only [CompT11.layLab, CompT11.wordOf, Option.map_some]
    exact congrArg some hcut.root_lab
  unfold SCShort.z4U
  cases hcase : SC.Phi.K4.k4case2 L0 b0 Bbuf ω (j₂ - j) (D8.T0D D) D.J (fun q => sp q = true) with
  | a =>
    have hr : D8.sigTD D (insert y σ) [] = D8.sigTD D σ [] := by
      refine hsig ?_
      rw [hroot]
      intro h
      exact hy_ne_v (j + 1) (by omega) (by omega) (Option.some.inj h).symm
    simp only [hz4f, hDu, SC.Proj.sp, hr]
  | b => rfl
  | d => rfl
  | c =>
    obtain ⟨m, hm1, halen, hla_lt, hregm, ha_take_lab, hblock⟩ :=
      chain_block_labels x w hL hb hDc hω hij hjj₂ hj₂ hw hcut hreal (st := st) hstop hy_not_str hcase
    set a := SC.Proj.k4a L0 Bbuf ω (j₂ - j) D.J with ha_def
    have ha_pos : 0 < a.length := by rw [halen]; exact Nat.mul_pos (by omega) (by omega)
    have hlabne : ∀ t, t ≤ a.length → j + 1 + t ≤ j₂ →
        D8.sigTD D (insert y σ) (a.take t) = D8.sigTD D σ (a.take t) := by
      intro t ht htj
      refine hsig ?_
      rw [ha_take_lab t ht]
      intro h
      exact hy_ne_v (j + 1 + t) (by omega) htj (Option.some.inj h).symm
    have hyT : SC.Proj.yT (SC.Proj.pN (d - 1)) (decide (D.u ∈ insert y σ)) (D8.sigTD D (insert y σ)) a =
        SC.Proj.yT (SC.Proj.pN (d - 1)) (decide (D.u ∈ σ)) (D8.sigTD D σ) a := by
      have ha_ne : a ≠ [] := List.ne_nil_of_length_pos ha_pos
      have h1 : D8.sigTD D (insert y σ) a = D8.sigTD D σ a := by
        have := hlabne a.length le_rfl (by omega)
        rwa [List.take_length] at this
      have h2 : D8.sigTD D (insert y σ) a.dropLast = D8.sigTD D σ a.dropLast := by
        rw [List.dropLast_eq_take]
        exact hlabne (a.length - 1) (by omega) (by omega)
      simp only [SC.Proj.yT, SC.Proj.parS, if_neg ha_ne, SC.Proj.sp, h1, h2]
    have hQ : SCShort.z4Q L0 b0 (D8.T0D D) sp st (some (a, SC.Proj.pN (d - 1)))
          (decide (D.u ∈ insert y σ)) (D8.sigTD D (insert y σ)) v' a =
        SCShort.z4Q L0 b0 (D8.T0D D) sp st (some (a, SC.Proj.pN (d - 1)))
          (decide (D.u ∈ σ)) (D8.sigTD D σ) v' a := by
      unfold SCShort.z4Q
      have := z4expQ_chain L0 b0 (D8.T0D D) sp st a (fun γ hγ => hsig (hleaf1 γ hγ))
        (fun γ hγ => hsig (hleaf2 γ hγ)) (some (a, SC.Proj.pN (d - 1))) (decide (D.u ∈ insert y σ)) v' ?_
        (a.length + 1) 0 (by simp)
      · rw [Nat.zero_mul, List.take_zero] at this
        rw [this]
        -- the pivot argument of the outer `parS` is the same on both sides after `hDu`
        simp only [hDu]
      · intro k hk1 _
        have hk : k < m := by
          by_contra hge
          have : m * L0 ≤ k * L0 := Nat.mul_le_mul_right L0 (by omega)
          rw [Nat.succ_mul] at hk1
          omega
        have hk_le : k * L0 ≤ a.length := by rw [halen]; exact Nat.mul_le_mul_right L0 (by omega)
        refine ⟨?_, fun γ hγ => hsig (hblock k hk γ hγ)⟩
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Nat.zero_mul, List.take_zero, SC.Proj.parS, ↓reduceIte, hDu]
        · have hkl_pos : 0 < k * L0 := Nat.mul_pos (Nat.pos_of_ne_zero hk0) (by omega)
          have hne : a.take (k * L0) ≠ [] := by
            intro h0
            have := congrArg List.length h0
            rw [List.length_take_of_le hk_le] at this
            simp at this
            omega
          have hdl : (a.take (k * L0)).dropLast = a.take (k * L0 - 1) := by
            rw [List.dropLast_eq_take, List.length_take_of_le hk_le,
              List.take_take, Nat.min_eq_left (by omega)]
          simp only [SC.Proj.parS, if_neg hne, hdl]
          exact hlabne (k * L0 - 1) (by omega) (by omega)
    dsimp only
    rw [hQ, hyT, hz4f, hz4f, hDu]

end Z4USpin

end CritFPTAS.CA1V2J.P7K.S4c
end
