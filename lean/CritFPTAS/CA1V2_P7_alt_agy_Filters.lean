import CritFPTAS.CA1V2_P7_alt_agy_TreeLoc
import CritFPTAS.CA1V2_P7_alt_agy_Geom
import CritFPTAS.d6phiFinal
import CritFPTAS.SCShortFinal
import CritFPTAS.CompT11
import CritFPTAS.d6phi2N_layoutT0_last_le

/-!
# CA-1 v2, P7 (altAgy). Geometric filters (`filterPair`) on nonzero recombined terms

Proves:
1. `geodesic_isGeoMap`: `D8.geodesic x` is a canonical shortest-path map (`SCShort.IsGeoMap`).
2. `plan_decay_bounds`: `0 < D8.decay (plan hd Q ε h) < 1`.
3. `T0D_balanced`: `4`-balance of `D8.T0D (D8.slot x w i n)`.
4. `arm_props_node` / `arm_props_leaf`: walk, injectivity, non-backtracking, and `natRun`
   invariance of `D8.arm` on both interior nodes and (possibly repeated-pin) leaves.
5. `k4_natRun_bound`: `(I2)` natural run bound `natRun ≤ 1 + la + Blast` (and `≤ following - 1 - i - (Dc + 2)`)
   for any nonzero recombined `(K4)` row or remote matrix test leg on a designated successor slot.
6. `g9_of_stoppedProb`: `(G9)` slope bound `FG9s S9 K9 m t` via `SCShort.g9_slope` for both
   `possible = true` and `possible = false`.
7. `filterPair_of_nonzero`: full discharge of `D4.filterPair L x w (placed c i) (placed c j)`
   on every nonzero recombined configuration via `SC.Phi.Filter.filter_exact` and `g9_of_stoppedProb`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.altAgy

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 D8
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SCCutsPre (Cut IsCut IsBal)

open private P4.Apart P4.grouped_slices P4.Slices P4.Slices.sep P4.accounts
  P4.Has P4.at_ob P4.cover_spans
  from CritFPTAS.CA1V2_P4
open private P5.wall_bounds from CritFPTAS.CA1V2_P5
open private P6.pivot_bounds from CritFPTAS.CA1V2_P6

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1. Geodesic map, decay bounds, balance, and arm properties -/

section BasicGeom
variable {d m : ℕ} (x : Instc d)

/-- `D8.geodesic x` satisfies `SCShort.IsGeoMap x.P.GS (D8.geodesic x)`. -/
theorem geodesic_isGeoMap : SCShort.IsGeoMap x.P.GS (D8.geodesic x) := by
  intro u v hreach
  have hne_top : x.P.GS.edist u v ≠ ⊤ := SimpleGraph.edist_ne_top_iff_reachable.mpr hreach
  obtain ⟨pw, hpw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
  let q := pw.toPath
  have hq_le : (q.1.length : ℕ∞) ≤ x.P.GS.edist u v := by
    calc (q.1.length : ℕ∞) ≤ (pw.length : ℕ∞) := Nat.cast_le.mpr (SimpleGraph.Walk.length_bypass_le_length pw)
      _ = x.P.GS.edist u v := by rw [hpw]
  have hq_ge : x.P.GS.edist u v ≤ (q.1.length : ℕ∞) := SimpleGraph.edist_le q.1
  have hq_eq : (q.1.length : ℕ∞) = x.P.GS.edist u v := le_antisymm hq_le hq_ge
  have hchain_sup : ∀ {a b : x.V} (p : x.P.GS.Walk a b), p.support.IsChain x.P.GS.Adj := by
    intro a b p; induction p with
    | nil => simp
    | @cons u' v' w' hadj p' ih =>
      cases p' with
      | nil => simp [hadj]
      | cons hadj2 p'' => exact List.isChain_cons_cons.mpr ⟨hadj, ih⟩
  have hsup_mem : q.1.support ∈ Walks.pl x.P.GS u v := by
    rw [Walks.mem_pl]
    refine ⟨?_, ?_, q.2.support_nodup, hchain_sup q.1⟩
    · rw [List.head?_eq_some_head q.1.support_ne_nil, q.1.head_support]
    · rw [List.getLast?_eq_some_getLast q.1.support_ne_nil, q.1.getLast_support]
  have hsup_len : ((q.1.support.length - 1 : ℕ) : ℕ∞) = x.P.GS.edist u v := by
    rw [SimpleGraph.Walk.length_support, Nat.add_sub_cancel]; exact hq_eq
  have hsome : ((Walks.pl x.P.GS u v).toList.find? fun A =>
      decide (((A.length - 1 : ℕ) : ℕ∞) = x.P.GS.edist u v)).isSome :=
    List.find?_isSome.mpr ⟨q.1.support, mem_toList.mpr hsup_mem, decide_eq_true hsup_len⟩
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp hsome
  have hAmem : A ∈ Walks.pl x.P.GS u v := mem_toList.mp (List.mem_of_find?_eq_some hA)
  have hAfd := List.find?_some hA
  have hAlen : ((A.length - 1 : ℕ) : ℕ∞) = x.P.GS.edist u v := of_decide_eq_true hAfd
  obtain ⟨hhd, hlt, hnd, hch⟩ := Walks.mem_pl.mp hAmem
  have hAne : A ≠ [] := fun h0 => by rw [h0] at hhd; simp at hhd
  simp only [D8.geodesic, hA, Option.getD_some]
  exact ⟨⟨hAne, hch⟩, hhd, hlt, hAlen, hnd⟩

/-- For the selected plan `L₀ = plan hd Q ε h`, the Z1 decay rate `D8.decay L₀` lies in `(0, 1)`. -/
theorem plan_decay_bounds (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    0 < D8.decay (plan hd Q ε h) ∧ D8.decay (plan hd Q ε h) < 1 := by
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hbeta : 0 < D0.beta hd ε := D0.beta_pos hd h
  have hstop : (4 : ℝ) ≤ (D0.stopSlope hd : ℝ) := by exact_mod_cast D0.stopSlope_ge hd
  have hcm : (1 : ℝ) ≤ (ConcreteCA1.L.CmT : ℝ) := by norm_num [ConcreteCA1.L.CmT]
  have hle : D0.beta hd ε ≤ Real.log (d : ℝ) / (64 * (ConcreteCA1.L.CmT : ℝ) * (D0.stopSlope hd : ℝ)) := by
    calc D0.beta hd ε ≤ D0.early hd ε := min_le_left _ _
      _ ≤ Real.log (d : ℝ) / (64 * (ConcreteCA1.L.CmT : ℝ) * (D0.stopSlope hd : ℝ)) :=
          le_trans (min_le_right _ _) (min_le_left _ _)
  have hlt : D0.beta hd ε < 4 * Real.log (d : ℝ) := by
    have h1 : Real.log (d : ℝ) / (64 * (ConcreteCA1.L.CmT : ℝ) * (D0.stopSlope hd : ℝ)) ≤ Real.log (d : ℝ) / 64 := by
      have hden : (64 : ℝ) ≤ 64 * (ConcreteCA1.L.CmT : ℝ) * (D0.stopSlope hd : ℝ) := by nlinarith
      exact div_le_div_of_nonneg_left hlog.le (by norm_num) hden
    linarith
  unfold D8.decay plan
  dsimp only
  exact ⟨div_pos hbeta (by positivity), (div_lt_one (by positivity)).mpr hlt⟩

/-- `T0D D` is `4`-balanced whenever `D.c` is a balanced cut. -/
theorem T0D_balanced (hd : 2 ≤ d) {u₀ pre : x.V} {c : Cut x.V (d - 1 + 1)}
    (hadj : x.P.GS.Adj pre u₀)
    (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some pre) c)
    (hbal : IsBal (d - 1 + 1) (some pre) 4 c) :
    PTree.Balanced 4 (CompT11.layT c) := by
  have hdeg : ∀ v : x.V, x.P.GS.degree v ≤ d - 1 + 1 + 1 := fun v => by
    have := x.P.GS_degree_le v; omega
  exact CompT11.N.cut_balanced_proof x.P.GS hdeg hadj hcut hbal

/-- Helper: extract length and pointwise elements from `List.mapM id`. -/
private theorem mapM_id_spec {α : Type*} (os : List (Option α)) (vs : List α)
    (h : os.mapM id = some vs) :
    vs.length = os.length ∧ ∀ (k : ℕ), os[k]? = (vs[k]?).map some := by
  induction os generalizing vs with
  | nil => simp at h; subst h; simp
  | cons o os ih =>
    cases o with
    | none => simp at h
    | some v0 =>
      simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_some] at h
      obtain ⟨v0', hv0', h1⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj hv0'
      obtain ⟨vs', hvs', h2⟩ := Option.bind_eq_some_iff.mp h1
      obtain rfl := Option.some.inj h2
      obtain ⟨hlen', hget'⟩ := ih vs' hvs'
      refine ⟨by simp [hlen'], fun k => ?_⟩
      cases k with
      | zero => simp
      | succ k' => simpa using hget' k'

private theorem mapM_id_isSome {α : Type*} (os : List (Option α))
    (h : ∀ o ∈ os, o.isSome) : (os.mapM id).isSome := by
  induction os with
  | nil => simp
  | cons o os ih =>
    obtain ⟨v0, rfl⟩ := Option.isSome_iff_exists.mp (h o List.mem_cons_self)
    obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp (ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    simp [List.mapM_cons, hvs]

/-- On a live path `w`, the slot `slotL (letterAt w ⟨j, hjlt⟩)` at vertex `D6.vertex x w j`
maps to `D6.vertex x w (j + 1)`. -/
private theorem bareVtx_succ_slot_eq (w : Word d x.t) (hw : x.P.live w)
    {j : ℕ} (hjlt : j < x.t) :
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

/-- Properties of `SCShort.armOf D.u (layLab D.c) z` for an interior node `z ∈ nodes (T0D D)`. -/
theorem arm_props_node (w : Word d x.t) (hw : x.P.live w)
    {j : ℕ} {s₀ : Fin d} {u₀ : x.V} {c : Cut x.V (d - 1 + 1)}
    (hj : j ≤ x.t)
    (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some (D6.vertex x w j)) c)
    (hreal : CompT11.IsRealize x.P.GS (D6.vertex x w j) (CompT11.layT c) (CompT11.layLab c))
    {z : SC.Proj.Pos (d - 1)} (hz : z ∈ SC.Proj.nodes (CompT11.layT c)) :
    ∃ A : List x.V, SCShort.armOf (D6.vertex x w j) (CompT11.layLab c) z = some A ∧
      SC.Phi.Filter.IsWalk x.P.GS A ∧ A.Nodup ∧ A.head? = some (D6.vertex x w j) ∧
      A.length = z.length + 2 ∧ A[1]? = some u₀ ∧ A.getLast? = CompT11.layLab c z ∧
      A.getLast? ≠ some (D6.vertex x w j) ∧
      (1 ≤ j → A[1]? ≠ some (D6.vertex x w (j - 1))) ∧
      (∀ (hjlt : j < x.t), s₀ ≠ AH.N.RD8S.slotL (letterAt w ⟨j, hjlt⟩) →
        A[1]? ≠ some (D6.vertex x w (j + 1))) := by
  let v := D6.vertex x w
  have hpref_some : ∀ k ≤ z.length, ∃ y, CompT11.layLab c (z.take k) = some y := fun k hk =>
    Option.isSome_iff_exists.mp (hreal.1 (z.take k) (nodes_of_prefix (List.take_prefix k z) hz))
  have hmapM : ((List.range (z.length + 1)).map (fun k => CompT11.layLab c (z.take k))).mapM id |>.isSome := by
    refine mapM_id_isSome _ fun y hy => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
    obtain ⟨vy, hvy⟩ := hpref_some k (Nat.lt_succ_iff.mp (List.mem_range.mp hk))
    simp [hvy]
  obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp hmapM
  obtain ⟨hlen_vs', hget_vs'⟩ := mapM_id_spec _ vs hvs
  have hlen_vs : vs.length = z.length + 1 := by simpa using hlen_vs'
  have hget_vs : ∀ k (hk : k < z.length + 1), CompT11.layLab c (z.take k) = some (vs[k]'(by omega)) := by
    intro k hk
    have h1 := hget_vs' k
    simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, id_eq] at h1
    rw [List.getElem?_eq_getElem (by omega)] at h1; exact Option.some.inj h1
  have hvs0 : vs[0]'(by omega) = u₀ := by
    have h0 := hget_vs 0 (Nat.zero_lt_succ _)
    simp only [List.take_zero, CompT11.layLab, CompT11.wordOf, Option.map_some, hcut.root_lab] at h0
    exact (Option.some.inj h0).symm
  have hvs_last : vs[z.length]'(by omega) = (CompT11.layLab c z).getD u₀ := by
    have hl := hget_vs z.length (Nat.lt_succ_self _)
    rw [List.take_length] at hl; rw [hl]; rfl
  have hadj_u0 : x.P.GS.Adj (v j) u₀ := by
    have hlab0 : CompT11.layLab c [] = some u₀ := by
      simp only [CompT11.layLab, CompT11.wordOf, Option.map_some]; exact congrArg some hcut.root_lab
    exact hreal.2.1 u₀ hlab0
  have hchain_vs : vs.IsChain x.P.GS.Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hk1 : k < z.length := by omega
    have hnd_k : z.take k ∈ SC.Proj.nodes (CompT11.layT c) := nodes_of_prefix (List.take_prefix k z) hz
    have hstep : z.take (k + 1) = z.take k ++ [z[k]'hk1] := List.take_succ_eq_append_getElem hk1
    have hl1 := hget_vs k (by omega)
    have hl2 := hget_vs (k + 1) (by omega)
    rw [hstep] at hl2
    exact hreal.2.2.1 (z.take k) hnd_k (z[k]'hk1) _ _ hl1 hl2
  have hwalk : SC.Phi.Filter.IsWalk x.P.GS (v j :: vs) := by
    refine ⟨List.cons_ne_nil _ _, ?_⟩
    cases hvs_nil : vs with
    | nil => simp [hvs_nil] at hlen_vs
    | cons v0 vs' =>
      have hv0 : v0 = u₀ := by simpa [hvs_nil] using hvs0
      rw [hvs_nil, hv0] at hchain_vs
      rw [hv0]; exact List.isChain_cons_cons.mpr ⟨hadj_u0, hchain_vs⟩
  have hnd_vs : vs.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b heq
    have hla := hget_vs a.val (by omega)
    have hlb := hget_vs b.val (by omega)
    have hnda : z.take a.val ∈ SC.Proj.nodes (CompT11.layT c) := nodes_of_prefix (List.take_prefix a.val z) hz
    have hndb : z.take b.val ∈ SC.Proj.nodes (CompT11.layT c) := nodes_of_prefix (List.take_prefix b.val z) hz
    have hteq := (layLab_inj_nodes hcut).1 hnda hndb (hla.trans ((congrArg some heq).trans hlb.symm))
    have := congrArg List.length hteq
    rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)] at this
    exact Fin.ext this
  have hnot_vj : v j ∉ vs := by
    intro hmem
    obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hmem
    have hlk := hget_vs k (by omega)
    rw [hvk] at hlk
    exact (layLab_inj_nodes hcut).2 (z.take k) (nodes_of_prefix (List.take_prefix k z) hz) hlk
  have hslot_ne_prev : 1 ≤ j → u₀ ≠ v (j - 1) := by
    intro hj1
    unfold D4.slotRoot at hroot
    obtain ⟨y, hy, hif⟩ := Option.bind_eq_some_iff.mp hroot
    split_ifs at hif with hyS; cases hif
    rw [if_neg (by omega : j ≠ 0)] at hy
    exact fun heq => (x.P.slot_adj (v j) (some (v (j - 1))) s₀ u₀ hy).2 (congrArg some heq.symm)
  have hslot_ne_next : ∀ (hjlt : j < x.t), s₀ ≠ AH.N.RD8S.slotL (letterAt w ⟨j, hjlt⟩) → u₀ ≠ v (j + 1) := by
    intro hjlt hne
    unfold D4.slotRoot at hroot
    obtain ⟨y, hy, hif⟩ := Option.bind_eq_some_iff.mp hroot
    split_ifs at hif with hyS; cases hif
    have hnext := bareVtx_succ_slot_eq x w hw hjlt
    intro heq
    have := x.P.slot_inj (v j) (if j = 0 then none else some (v (j - 1)))
      s₀ (AH.N.RD8S.slotL (letterAt w ⟨j, hjlt⟩)) u₀ hy (heq ▸ hnext)
    exact hne this
  have h1eq : (v j :: vs)[1]? = some u₀ := by
    simp [List.getElem?_eq_getElem (by omega : 0 < vs.length), hvs0]
  refine ⟨v j :: vs, by dsimp only [v]; simp [SCShort.armOf, hvs], hwalk, List.nodup_cons.mpr ⟨hnot_vj, hnd_vs⟩,
    rfl, by simp [hlen_vs], h1eq, ?_, ?_,
    fun hj1 h => hslot_ne_prev hj1 (Option.some.inj (h1eq.symm.trans h)),
    fun hjlt hne h => hslot_ne_next hjlt hne (Option.some.inj (h1eq.symm.trans h))⟩
  · have hlz := hget_vs z.length (Nat.lt_succ_self _)
    rw [List.take_length] at hlz
    rw [List.getLast?_eq_getElem?, List.length_cons, hlen_vs, Nat.add_sub_cancel]
    simp [hlz]
  · intro hlast
    have hmem : v j ∈ vs := by
      have hlz := hget_vs z.length (Nat.lt_succ_self _)
      rw [List.take_length] at hlz
      rw [List.getLast?_eq_getElem?, List.length_cons, hlen_vs, Nat.add_sub_cancel] at hlast
      simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem (by omega : z.length < vs.length)] at hlast
      have hveq : vs[z.length]'(by omega) = v j := Option.some.inj hlast
      rw [← hveq]; exact List.getElem_mem _
    exact hnot_vj hmem

/-- `natRun` of a simple list followed by an already-visited vertex equals `natRun` of the prefix
(since `v` is injective on `0..N`). -/
theorem natRun_snoc_dup {V : Type*} [DecidableEq V] (v : ℕ → V) (N : ℕ)
    (hinj : ∀ a b, a ≤ N → b ≤ N → v a = v b → a = b)
    (i : ℕ) (hi : i ≤ N) {A : List V} {y : V}
    (hA0 : A.head? = some (v i)) (hy : y ∈ A) :
    SC.Phi.Filter.natRun v N i (A ++ [y]) = SC.Phi.Filter.natRun v N i A := by
  have hstep : ∀ (B : List V) (k : ℕ), k ≤ N → B.head? = some (v k) →
      (SC.Phi.Filter.natRun v N k B + 1 = B.length ∧ k + (B.length - 1) ≤ N ∧
        ∀ r (hr : r < B.length), B[r] = v (k + r)) ∨
      (SC.Phi.Filter.natRun v N k (B ++ [y]) = SC.Phi.Filter.natRun v N k B) := by
    intro B; induction B with
    | nil => intro k _ h0; simp at h0
    | cons a B ih =>
      intro k hk h0
      simp only [List.head?_cons, Option.some.injEq] at h0; subst h0
      cases B with
      | nil =>
        left
        refine ⟨by simp [SC.Phi.Filter.natRun], by simpa using hk, fun r hr => ?_⟩
        have hr0 : r = 0 := by simp at hr; omega
        subst hr0; simp
      | cons b B' =>
        simp only [List.cons_append, SC.Phi.Filter.natRun]
        by_cases hc : b = v (k + 1) ∧ k + 1 ≤ N
        · rw [if_pos hc, if_pos hc]
          obtain ⟨rfl, hk1⟩ := hc
          rcases ih (k + 1) hk1 rfl with ⟨hlen, hle, hall⟩ | heq
          · left
            refine ⟨by simp [hlen], by simp at hle ⊢; omega, fun r hr => ?_⟩
            cases r with
            | zero => simp
            | succ r' =>
              have := hall r' (by simp at hr ⊢; omega)
              simpa [Nat.add_assoc, Nat.add_comm 1 r'] using this
          · right; exact congrArg (· + 1) heq
        · right; rw [if_neg hc, if_neg hc]
  rcases hstep A i hi hA0 with ⟨hlen, hle, hall⟩ | heq
  · -- `A` matches `v i, v (i+1), ..., v (i + A.length - 1)` completely!
    -- Show `natRun v N i (A ++ [y]) = A.length - 1 = natRun v N i A` because `y ≠ v (i + A.length)`!
    obtain ⟨r, hr, hyr⟩ := List.mem_iff_getElem.mp hy
    have hyv : y = v (i + r) := hyr.symm.trans (hall r hr)
    have hrun_eq : ∀ (B : List V) (k : ℕ), k ≤ N → B ≠ [] →
        (∀ r (hr : r < B.length), B[r] = v (k + r)) → k + (B.length - 1) ≤ N →
        (k + B.length ≤ N → y ≠ v (k + B.length)) →
        SC.Phi.Filter.natRun v N k (B ++ [y]) = B.length - 1 := by
      intro B; induction B with
      | nil => intro _ _ hne; exact absurd rfl hne
      | cons a B ih =>
        intro k hk _ hB hleB hyne
        cases B with
        | nil =>
          simp only [List.cons_append, List.nil_append, SC.Phi.Filter.natRun, List.length_singleton, Nat.sub_self]
          rw [if_neg]
          rintro ⟨heq, hk1⟩
          exact hyne hk1 heq
        | cons b B' =>
          have hb : b = v (k + 1) := hB 1 (by simp)
          have hk1 : k + 1 ≤ N := by simp at hleB; omega
          have hsub := ih (k + 1) hk1 (List.cons_ne_nil _ _)
            (fun r hr => by have := hB (r + 1) (by simp at hr ⊢; omega); simpa [Nat.add_assoc, Nat.add_comm 1 r] using this)
            (by simp at hleB ⊢; omega)
            (fun hkn => by have := hyne (by simp at hkn ⊢; omega); simpa [Nat.add_assoc, Nat.add_comm 1] using this)
          rw [List.cons_append, List.cons_append, SC.Phi.Filter.natRun, if_pos ⟨hb, hk1⟩]
          rw [show b :: (B' ++ [y]) = (b :: B') ++ [y] from rfl, hsub]; simp
    have hAne : A ≠ [] := fun h0 => by rw [h0] at hA0; simp at hA0
    have hyne : i + A.length ≤ N → y ≠ v (i + A.length) := by
      intro hleN heq
      rw [hyv] at heq
      have := hinj (i + r) (i + A.length) (by omega) hleN heq
      omega
    rw [hrun_eq A i hi hAne hall hle hyne]; omega
  · exact heq

/-- For a leaf `γ ∈ leaves (layout)` with `layLab c γ = some y`, `armOf γ` has `armOf γ.dropLast`
as a simple walk prefix with the same `[1]?` and same `natRun` when `y` repeats! -/
theorem arm_props_leaf (w : Word d x.t) (hw : x.P.live w)
    {j : ℕ} {s₀ : Fin d} {u₀ : x.V} {c : Cut x.V (d - 1 + 1)}
    (hj : j ≤ x.t)
    (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some (D6.vertex x w j)) c)
    (hreal : CompT11.IsRealize x.P.GS (D6.vertex x w j) (CompT11.layT c) (CompT11.layLab c))
    {b0 : ℕ} {sp : SC.Proj.Pos (d - 1) → Bool}
    {γ : SC.Proj.Pos (d - 1)} (hγ : γ ∈ SC.Proj.leaves (SC.Proj.shortAt b0 (CompT11.layT c) sp))
    {y : x.V} (hy : CompT11.layLab c γ = some y) :
    ∃ A : List x.V, SCShort.armOf (D6.vertex x w j) (CompT11.layLab c) γ = some A ∧
      let A' := if A.Nodup then A else A.dropLast
      SC.Phi.Filter.IsWalk x.P.GS A' ∧ A'.Nodup ∧ A'.head? = some (D6.vertex x w j) ∧
      2 ≤ A'.length ∧ A'[1]? = some u₀ ∧ A.length = γ.length + 2 ∧ A.getLast? = some y ∧
      A'[1]? = A[1]? ∧
      (A' = A ∨ (A' = A.dropLast ∧ A'.getLast? = CompT11.layLab c γ.dropLast)) ∧
      SC.Phi.Filter.natRun (D6.vertex x w) x.t j A' = SC.Phi.Filter.natRun (D6.vertex x w) x.t j A ∧
      (1 ≤ j → A'[1]? ≠ some (D6.vertex x w (j - 1))) ∧
      (∀ (hjlt : j < x.t), s₀ ≠ AH.N.RD8S.slotL (letterAt w ⟨j, hjlt⟩) →
        A'[1]? ≠ some (D6.vertex x w (j + 1))) := by
  have hT0_ne : CompT11.layT c ≠ leaf := by
    unfold CompT11.layT; simp [CompT11.treeOf, hcut.root_mem]
  have hγ_ne : γ ≠ [] := by
    intro h0; subst h0
    cases h : CompT11.layT c with
    | leaf => exact hT0_ne h
    | node c' =>
      rw [h] at hγ
      simp only [SC.Proj.shortAt] at hγ
      split_ifs at hγ
      · simp [PTree.cap, SC.Proj.leaves] at hγ
      · simp [SC.Proj.leaves] at hγ
  have hpar_nd : γ.dropLast ∈ SC.Proj.nodes (CompT11.layT c) := by
    have hγ_all : γ ∈ SCShort.allPos (CompT11.layT c) :=
      (allPos_shortAt_sub b0 sp (CompT11.layT c)).2 hγ
    rcases mem_union.mp hγ_all with hnd | hlf
    · exact nodes_of_prefix (List.dropLast_prefix γ) hnd
    · rcases List.eq_nil_or_concat γ with rfl | ⟨α, k, hγeq⟩
      · exact absurd rfl hγ_ne
      rw [List.concat_eq_append] at hγeq
      rw [hγeq, List.dropLast_concat]
      -- Parent of a leaf in a tree is a node!
      have aux : ∀ (t : PTree (d - 1)) (p : SC.Proj.Pos (d - 1)) (k : Fin (d - 1 + 1)),
          p ++ [k] ∈ SC.Proj.leaves t → p ∈ SC.Proj.nodes t := by
        intro t; induction t with
        | leaf => intro p k h; simp [SC.Proj.leaves] at h
        | node c' ih =>
          intro p k h
          cases p with
          | nil => exact CompT11.nil_mem_nodes_node_t11 c'
          | cons a p' =>
            have := (CompT11.N.mem_leaves_node_t11).mp h
            obtain ⟨j', δ, hcons, hδ⟩ := this
            obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
            exact (CompT11.mem_nodes_cons_t11 a p').mpr (ih a p' k hδ)
      exact aux (CompT11.layT c) α k (hγeq ▸ hlf)
  obtain ⟨A_pre, hA_pre, hwalk_pre, hnd_pre, hhd_pre, hlen_pre, h1_pre, hlast_pre, _, hne_prev, hne_next⟩ :=
    arm_props_node x w hw hj hroot hcut hreal hpar_nd
  have hdl_len : γ.dropLast.length + 1 = γ.length := by
    rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hγ_ne; omega
  have hA_eq : SCShort.armOf (D6.vertex x w j) (CompT11.layLab c) γ = some (A_pre ++ [y]) := by
    unfold SCShort.armOf at hA_pre ⊢
    dsimp only at hA_pre ⊢
    cases hmp : ((List.range (γ.dropLast.length + 1)).map (fun k => CompT11.layLab c (γ.dropLast.take k))).mapM id with
    | none => rw [hmp] at hA_pre; simp at hA_pre
    | some vs =>
      rw [hmp] at hA_pre; cases hA_pre
      have hrange : List.range (γ.length + 1) = List.range (γ.dropLast.length + 1) ++ [γ.length] := by
        rw [← hdl_len, List.range_succ]
      have hmap_eq : (List.range (γ.length + 1)).map (fun k => CompT11.layLab c (γ.take k)) =
          (List.range (γ.dropLast.length + 1)).map (fun k => CompT11.layLab c (γ.dropLast.take k)) ++ [some y] := by
        rw [hrange, List.map_append, List.map_singleton, List.take_length, hy]
        congr 1
        refine List.map_congr_left fun k hk => ?_
        have hkl : k ≤ γ.dropLast.length := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
        have htk : γ.dropLast.take k = γ.take k := by
          rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]
        rw [htk]
      rw [hmap_eq, List.mapM_append, hmp]
      simp
  -- Check adjacency `A_pre.getLast ~ y`
  have hadj_y : ∃ vpar, A_pre.getLast? = some vpar ∧ x.P.GS.Adj vpar y := by
    obtain ⟨vpar, hvpar⟩ := Option.isSome_iff_exists.mp (hreal.1 γ.dropLast hpar_nd)
    refine ⟨vpar, hlast_pre.trans hvpar, ?_⟩
    obtain ⟨δ, hδ, hwδ, hlabδ⟩ := CompT11.layLab_word_t11 c hcut.root_mem hy
    obtain ⟨α, i₀, hwa, rfl⟩ := wordOf_dropLast hγ_ne hwδ
    have hadj_c := hcut.adj (α ++ [i₀]) hδ (by simp)
    rw [List.dropLast_concat, hlabδ] at hadj_c
    have hlab_par : CompT11.layLab c γ.dropLast = some (c.lab α) := by simp [CompT11.layLab, hwa]
    rw [Option.some.inj (hvpar.symm.trans hlab_par)]
    exact hadj_c
  refine ⟨A_pre ++ [y], hA_eq, ?_⟩
  dsimp only
  have h1_snoc : (A_pre ++ [y])[1]? = some u₀ := by
    rw [List.getElem?_append_left (by omega : 1 < A_pre.length)]; exact h1_pre
  have hdl_snoc : (A_pre ++ [y]).dropLast = A_pre := List.dropLast_concat
  by_cases hnd : (A_pre ++ [y]).Nodup
  · rw [if_pos hnd]
    obtain ⟨vpar, hvpar, hadj⟩ := hadj_y
    have hwalk_snoc : SC.Phi.Filter.IsWalk x.P.GS (A_pre ++ [y]) := by
      refine ⟨by simp, List.isChain_append.mpr ⟨hwalk_pre.2, List.isChain_singleton y, fun a ha b hb => ?_⟩⟩
      have ha' : vpar = a := Option.some.inj (hvpar.symm.trans ha)
      have hb' : y = b := Option.some.inj (by simpa using hb)
      rw [← ha', ← hb']; exact hadj
    exact ⟨hwalk_snoc, hnd, by rw [List.head?_append_of_ne_nil _ hwalk_pre.1]; exact hhd_pre,
      by simp; omega, h1_snoc, by simp [hlen_pre]; omega, by simp, rfl, Or.inl rfl, rfl,
      fun hj1 => by rw [h1_snoc, ← h1_pre]; exact hne_prev hj1,
      fun hjlt hne => by rw [h1_snoc, ← h1_pre]; exact hne_next hjlt hne⟩
  · rw [if_neg hnd, hdl_snoc]
    have hy_mem : y ∈ A_pre := by
      by_contra hnm; exact hnd (List.nodup_append.mpr ⟨hnd_pre, List.nodup_singleton y, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; exact fun h => hnm (h ▸ ha)⟩)
    have hbare_p := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
    have hrun := natRun_snoc_dup (D6.vertex x w) x.t hbare_p.2.2.1 j hj hhd_pre hy_mem
    exact ⟨hwalk_pre, hnd_pre, hhd_pre, by omega, h1_pre, by simp [hlen_pre]; omega, by simp,
      h1_pre.trans h1_snoc.symm, Or.inr ⟨rfl, hlast_pre⟩, hrun.symm, hne_prev, hne_next⟩

end BasicGeom

/-! ## Section 2. `(K4)` natural run bound `(I2)` and `(G9)` slope bound -/

section K4AndG9
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- If `a` is reached through regular blocks and `a <+: z`, then `expC` with override `some (a, pa)`
vanishes at `z`. -/
theorem expC_eq_zero_of_ov_prefix {L0 : ℕ} (hL : 1 ≤ L0) {T : PTree (d - 1)}
    {isReg : SC.Proj.Pos (d - 1) → Bool} {a z : SC.Proj.Pos (d - 1)} {pa : ℝ}
    (hreach : SC.Proj.Reach L0 isReg a) (hp : a <+: z) (σu : Bool) (σ : SC.Proj.Pos (d - 1) → Bool) :
    SC.Proj.k3C L0 T isReg (some (a, pa)) σu σ z = 0 := by
  unfold SC.Proj.k3C
  split_ifs with hz
  · obtain ⟨m, hm1, halen, hregm⟩ := hreach
    have aux : ∀ k < m, ∀ f, m - k ≤ f →
        SC.Proj.expC L0 T isReg (some (a, pa)) σu σ f (a.take (k * L0)) z = 0 := by
      intro k hk; induction hdiff : m - k generalizing k with
      | zero => intro _ _; omega
      | succ d0 ih =>
        intro f hf
        cases f with
        | zero => omega
        | succ f' =>
          have hklt : k < m := hk
          have hpref_k : a.take (k * L0) <+: z := (List.take_prefix (k * L0) a).trans hp
          have hlen_k : (a.take (k * L0)).length = k * L0 := List.length_take_of_le (by rw [halen]; nlinarith)
          have hnot_lt : ¬ z.length < (a.take (k * L0)).length + L0 := by
            have := hp.length_le; rw [hlen_k]; nlinarith
          have htk_next : z.take ((a.take (k * L0)).length + L0) = a.take ((k + 1) * L0) := by
            obtain ⟨t, rfl⟩ := hp
            rw [hlen_k, show k * L0 + L0 = (k + 1) * L0 by ring,
                List.take_append_of_le_length (by rw [halen]; nlinarith)]
          unfold SC.Proj.expC
          rw [if_pos hpref_k, if_pos (hregm k hklt), if_neg hnot_lt, htk_next]
          by_cases hd0 : d0 = 0
          · have hkeq : k + 1 = m := by omega
            have ha_eq : a.take ((k + 1) * L0) = a := by rw [hkeq, ← halen, List.take_length]
            rw [if_pos (by simp [ha_eq])]
          · split_ifs
            · rfl
            · rw [ih (k + 1) (by omega) (by omega) f' (by omega), mul_zero]
    have hm_le : m ≤ z.length + 1 := by
      have := hp.length_le; nlinarith
    simpa using aux 0 (by omega) (z.length + 1) hm_le
  · rfl

/-- If `a` is reached through regular blocks and `a <+: γ` with `a ≠ γ`, then toggling `st` at `γ`
leaves `expC` with override `some (a, pa)` at any `z` unchanged! -/
theorem k3C_ov_indep_below {L0 b0 : ℕ} (hL : 1 ≤ L0) {T0 : PTree (d - 1)}
    {sp : SC.Proj.Pos (d - 1) → Bool} {a : SC.Proj.Pos (d - 1)} {pa : ℝ}
    (hreach : SC.Proj.Reach L0 (SC.Proj.isRegOf L0 b0 T0 sp) a)
    {st₁ st₂ : SC.Proj.Pos (d - 1) → Bool}
    (hst : ∀ q, ¬ (a <+: q ∧ a ≠ q) → st₁ q = st₂ q)
    (σu : Bool) (σ : SC.Proj.Pos (d - 1) → Bool) (z : SC.Proj.Pos (d - 1)) :
    SC.Proj.k3C L0 (SC.Proj.actT b0 T0 sp st₁) (SC.Proj.isRegOf L0 b0 T0 sp) (some (a, pa)) σu σ z =
      SC.Proj.k3C L0 (SC.Proj.actT b0 T0 sp st₂) (SC.Proj.isRegOf L0 b0 T0 sp) (some (a, pa)) σu σ z := by
  by_cases haz : a <+: z
  · rw [expC_eq_zero_of_ov_prefix hL hreach haz, expC_eq_zero_of_ov_prefix hL hreach haz]
  · -- Show `cutAt (actT st₁) a = cutAt (actT st₂) a`!
    have hcut_eq : ∀ (t : PTree (d - 1)) (p : SC.Proj.Pos (d - 1))
        (u₁ u₂ : SC.Proj.Pos (d - 1) → Bool),
        (∀ q, ¬ (p <+: q ∧ p ≠ q) → u₁ q = u₂ q) →
        SC.Proj.cutAt (SC.Proj.promAt t u₁) p = SC.Proj.cutAt (SC.Proj.promAt t u₂) p := by
      intro t; induction t with
      | leaf => intro _ _ _ _; simp [SC.Proj.promAt]
      | node c ih =>
        intro p u₁ u₂ hu
        cases p with
        | nil => simp [SC.Proj.cutAt]
        | cons k p' =>
          have hst_ch : ∀ i : Fin (d - 1 + 1), u₁ [i] = u₂ [i] := fun i =>
            hu [i] (by
              rintro ⟨hpref, hne⟩
              cases p' with
              | nil =>
                have : [k] = [i] := by
                  obtain ⟨rfl, htail⟩ := List.cons_prefix_cons.mp hpref
                  cases List.eq_nil_of_prefix_nil htail; rfl
                exact hne this
              | cons _ _ =>
                have := hpref.length_le; simp at this)
          simp only [SC.Proj.promAt]
          have hex_iff : (∃ i, SC.Proj.isLeaf (c i) = true ∧ u₁ [i] = true) ↔
              (∃ i, SC.Proj.isLeaf (c i) = true ∧ u₂ [i] = true) := by
            simp_rw [hst_ch]
          by_cases hex : ∃ i, SC.Proj.isLeaf (c i) = true ∧ u₁ [i] = true
          · rw [if_pos hex, if_pos (hex_iff.mp hex)]
          · rw [if_neg hex, if_neg (mt hex_iff.mpr hex)]
            simp only [SC.Proj.cutAt]
            congr 1; funext j
            by_cases hjk : j = k
            · subst hjk; rw [if_pos rfl, if_pos rfl]
              exact ih j p' (fun δ => u₁ (j :: δ)) (fun δ => u₂ (j :: δ)) fun q hq =>
                hu (j :: q) fun ⟨h1, h2⟩ => hq ⟨(List.cons_prefix_cons.mp h1).2, fun h => h2 (by rw [h])⟩
            · rw [if_neg hjk, if_neg hjk]
              have hprom_eq : ∀ (t' : PTree (d - 1)) (v₁ v₂ : SC.Proj.Pos (d - 1) → Bool),
                  (∀ q, v₁ q = v₂ q) → SC.Proj.promAt t' v₁ = SC.Proj.promAt t' v₂ := by
                intro t'; induction t' with
                | leaf => intro _ _ _; rfl
                | node c' ih' =>
                  intro v₁ v₂ hv; simp only [SC.Proj.promAt]
                  have : (∃ i, SC.Proj.isLeaf (c' i) = true ∧ v₁ [i] = true) ↔
                      (∃ i, SC.Proj.isLeaf (c' i) = true ∧ v₂ [i] = true) :=
                    ⟨fun ⟨i, h1, h2⟩ => ⟨i, h1, by rw [← hv]; exact h2⟩,
                     fun ⟨i, h1, h2⟩ => ⟨i, h1, by rw [hv]; exact h2⟩⟩
                  by_cases h1 : ∃ i, SC.Proj.isLeaf (c' i) = true ∧ v₁ [i] = true
                  · rw [if_pos h1, if_pos (this.mp h1)]
                  · rw [if_neg h1, if_neg (mt this.mpr h1)]
                    congr 1; funext i; exact ih' i _ _ fun δ => hv (i :: δ)
              exact hprom_eq (c j) _ _ fun q => hu (j :: q) fun ⟨h1, _⟩ => hjk (List.cons_prefix_cons.mp h1).1.symm
    have hact_cut : SC.Proj.cutAt (SC.Proj.actT b0 T0 sp st₁) a = SC.Proj.cutAt (SC.Proj.actT b0 T0 sp st₂) a :=
      hcut_eq (SC.Proj.shortAt b0 T0 sp) a st₁ st₂ hst
    have htvO_eq : ∀ r, SC.Proj.tf (SC.Proj.actT b0 T0 sp st₁) σ (some (a, pa)) r =
        SC.Proj.tf (SC.Proj.actT b0 T0 sp st₂) σ (some (a, pa)) r := fun r => by
      simp only [SC.Proj.tf, SC.Proj.tvO, hact_cut]
    -- For any `q` incomparable to `p` (`¬ (p <+: q)` and `¬ (q <+: p)`), `sub q` is preserved by `cutAt t p`,
    -- and for ANY `q` with `¬ (p <+: q)`, `q ∈ nodes (cutAt t p) ↔ q ∈ nodes t`!
    have hnodes_cut : ∀ (t : PTree (d - 1)) (p q : SC.Proj.Pos (d - 1)), ¬ (p <+: q) →
        (q ∈ SC.Proj.nodes (SC.Proj.cutAt t p) ↔ q ∈ SC.Proj.nodes t) := by
      intro t p q; induction p generalizing t q with
      | nil => intro h; exact absurd List.nil_prefix h
      | cons k p' ih =>
        intro hnp; cases t with
        | leaf => simp [SC.Proj.cutAt]
        | node c =>
          cases q with
          | nil => simp [SC.Proj.cutAt, SC.Proj.nodes]
          | cons j q' =>
            simp only [SC.Proj.cutAt, CompT11.mem_nodes_cons_t11]
            by_cases hjk : j = k
            · subst hjk; rw [if_pos rfl]
              exact ih (c j) q' (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
            · rw [if_neg hjk]
    have hsub_cut : ∀ (t : PTree (d - 1)) (p q : SC.Proj.Pos (d - 1)), ¬ (p <+: q) → ¬ (q <+: p) →
        (SC.Proj.cutAt t p).sub q = t.sub q := by
      intro t p q; induction p generalizing t q with
      | nil => intro h; exact absurd List.nil_prefix h
      | cons k p' ih =>
        intro hnp hnq; cases t with
        | leaf => simp [SC.Proj.cutAt]
        | node c =>
          cases q with
          | nil => exact absurd List.nil_prefix hnq
          | cons j q' =>
            simp only [SC.Proj.cutAt, PTree.sub]
            by_cases hjk : j = k
            · subst hjk; rw [if_pos rfl]
              exact ih (c j) q' (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
                (fun h => hnq (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
            · rw [if_neg hjk]
    have hz_nodes : z ∈ SC.Proj.nodes (SC.Proj.actT b0 T0 sp st₁) ↔ z ∈ SC.Proj.nodes (SC.Proj.actT b0 T0 sp st₂) := by
      rw [← hnodes_cut _ a z haz, hact_cut, hnodes_cut _ a z haz]
    have hsub_eq : ∀ r, ¬ (a <+: r) → ¬ (r <+: a) →
        (SC.Proj.actT b0 T0 sp st₁).sub r = (SC.Proj.actT b0 T0 sp st₂).sub r := fun r hnr1 hnr2 => by
      rw [← hsub_cut _ a r hnr1 hnr2, hact_cut, hsub_cut _ a r hnr1 hnr2]
    obtain ⟨m_a, hm_a1, ha_len, ha_reg⟩ := hreach
    have hexp_eq : ∀ f (k : ℕ), k * L0 ≤ z.length → ¬ (a <+: z.take (k * L0)) →
        SC.Proj.expC L0 (SC.Proj.actT b0 T0 sp st₁) (SC.Proj.isRegOf L0 b0 T0 sp) (some (a, pa)) σu σ f (z.take (k * L0)) z =
        SC.Proj.expC L0 (SC.Proj.actT b0 T0 sp st₂) (SC.Proj.isRegOf L0 b0 T0 sp) (some (a, pa)) σu σ f (z.take (k * L0)) z := by
      intro f; induction f with
      | zero => intro _ _ _; rfl
      | succ f ihf =>
        intro k hkz hnr
        unfold SC.Proj.expC
        split_ifs with h1 h2 h3 h4
        · simp only [SC.Proj.bC, htvO_eq]
        · rfl
        · simp only [SC.Proj.bA, htvO_eq]
          have hlen_r : (z.take (k * L0)).length = k * L0 := List.length_take_of_le hkz
          have hnext : z.take ((z.take (k * L0)).length + L0) = z.take ((k + 1) * L0) := by
            rw [hlen_r, show k * L0 + L0 = (k + 1) * L0 by ring]
          rw [hnext]
          congr 1
          refine ihf (k + 1) (by rw [hlen_r] at h3; nlinarith) fun ha_pref => haz (ha_pref.trans (List.take_prefix _ z))
        · have hnr2 : ¬ (z.take (k * L0) <+: a) := by
            intro hpref_a
            have hlen_r : (z.take (k * L0)).length = k * L0 := List.length_take_of_le hkz
            have hk_lt : k < m_a := by
              have := hpref_a.length_le; rw [hlen_r, ha_len] at this
              by_contra hge; push Not at hge
              have hkeq : k = m_a := by nlinarith
              have heq : z.take (k * L0) = a := hpref_a.eq_of_length (by rw [hlen_r, ha_len, hkeq])
              exact hnr (heq ▸ List.prefix_rfl)
            have heq_tk : z.take (k * L0) = a.take (k * L0) := by
              obtain ⟨t, ht⟩ := hpref_a
              rw [← ht, List.take_left' hlen_r]
            rw [heq_tk] at h2
            exact h2 (ha_reg k hk_lt)
          simp only [SC.Proj.lC, hsub_eq _ hnr hnr2]
        · rfl
    unfold SC.Proj.k3C
    by_cases hz1 : z ∈ SC.Proj.nodes (SC.Proj.actT b0 T0 sp st₁)
    · rw [if_pos hz1, if_pos (hz_nodes.mp hz1)]
      simpa using hexp_eq (z.length + 1) 0 (by simp) (by
        simp only [Nat.zero_mul, List.take_zero]; intro h; exact haz (h.trans List.nil_prefix))
    · rw [if_neg hz1, if_neg (mt hz_nodes.mpr hz1)]

theorem node_of_sub_mn {t s : PTree (d - 1)} {p δ : SC.Proj.Pos (d - 1)}
    (hs : t.sub p = some s) (hδ : δ.length < s.mn) : p ++ δ ∈ SC.Proj.nodes t := by
  have haux : ∀ (u : PTree (d - 1)) (q : SC.Proj.Pos (d - 1)), q.length < u.mn → q ∈ SC.Proj.nodes u := by
    intro u; induction u with
    | leaf => intro q hq; simp [PTree.mn] at hq
    | node c ih =>
      intro q hq; cases q with
      | nil => exact CompT11.nil_mem_nodes_node_t11 c
      | cons a q' =>
        have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i => (c i).mn) ≤ (c a).mn :=
          Finset.inf'_le (f := fun i => (c i).mn) (Finset.mem_univ a)
        simp only [PTree.mn, List.length_cons] at hq
        exact (CompT11.mem_nodes_cons_t11 a q').mpr (ih a q' (by omega))
  induction p generalizing t with
  | nil => rw [PTree.sub_nil] at hs; cases hs; exact haux _ δ hδ
  | cons a p' ihp =>
    cases t with
    | leaf => simp [PTree.sub] at hs
    | node c => exact (CompT11.mem_nodes_cons_t11 a (p' ++ δ)).mpr (ihp hs)

theorem layoutAux_regular_sub {L0 b0 f : ℕ} {t : PTree (d - 1)} {q : SC.Proj.Pos (d - 1)}
    (hq : (q, PieceKind.regular) ∈ Layout2.layoutAux L0 b0 f t) :
    ∃ s, t.sub q = some s ∧ L0 + b0 + 2 ≤ s.mn := by
  induction f generalizing t q with
  | zero =>
    simp only [Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq] at hq
    obtain ⟨rfl, hk0⟩ := hq; unfold Layout2.blockKind at hk0
    split_ifs at hk0 with hcond
    · exact ⟨t, PTree.sub_nil t, hcond⟩
  | succ f ihf =>
    unfold Layout2.layoutAux at hq; split_ifs at hq with hcond
    · rcases List.mem_cons.mp hq with h0 | h1
      · obtain ⟨rfl, _⟩ := Prod.mk.inj h0; exact ⟨t, PTree.sub_nil t, hcond.2⟩
      · obtain ⟨q1, _, hq1⟩ := List.mem_flatMap.mp h1
        cases hsq1 : t.sub q1 with
        | none => rw [hsq1] at hq1; simp at hq1
        | some s1 =>
          rw [hsq1] at hq1; obtain ⟨⟨q2, k2⟩, hq2, hq2eq⟩ := List.mem_map.mp hq1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq2eq
          obtain ⟨sq, hsq, hmnq⟩ := ihf hq2
          exact ⟨sq, by rw [N2.sub_append, hsq1]; exact hsq, hmnq⟩
    · simp at hq

theorem allPos_sub_mx {t : PTree (d - 1)} {p u : SC.Proj.Pos (d - 1)}
    (hu : p ++ u ∈ SCShort.allPos t) : ∃ s, t.sub p = some s ∧ u.length ≤ s.mx := by
  induction p generalizing t with
  | nil =>
    refine ⟨t, PTree.sub_nil t, ?_⟩
    have aux_mx : ∀ (t1 : PTree (d - 1)) (u1 : SC.Proj.Pos (d - 1)),
        u1 ∈ SCShort.allPos t1 → u1.length ≤ t1.mx := by
      intro t1; induction t1 with
      | leaf => intro u1 hu1; simp [SCShort.allPos, SC.Proj.nodes, SC.Proj.leaves] at hu1; subst hu1; simp
      | node c1 ih1 =>
        intro u1 hu1
        rcases mem_union.mp hu1 with hn | hl
        · rcases mem_insert.mp hn with rfl | hn'
          · simp
          · obtain ⟨i1, _, hu'⟩ := mem_biUnion.mp hn'
            obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hu'
            have := ih1 i1 v1 (mem_union_left _ hv1)
            have hsup : (c1 i1).mx ≤ Finset.univ.sup (fun i => (c1 i).mx) :=
              Finset.le_sup (f := fun i => (c1 i).mx) (mem_univ i1)
            simp only [PTree.mx, List.length_cons]; omega
        · obtain ⟨i1, _, hu'⟩ := mem_biUnion.mp hl
          obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hu'
          have := ih1 i1 v1 (mem_union_right _ hv1)
          have hsup : (c1 i1).mx ≤ Finset.univ.sup (fun i => (c1 i).mx) :=
            Finset.le_sup (f := fun i => (c1 i).mx) (mem_univ i1)
          simp only [PTree.mx, List.length_cons]; omega
    exact aux_mx t u hu
  | cons a p ihp =>
    cases t with
    | leaf => simp [SCShort.allPos, SC.Proj.nodes, SC.Proj.leaves] at hu
    | node c' =>
      have hu' : p ++ u ∈ SCShort.allPos (c' a) := by
        rcases mem_union.mp hu with hn | hl
        · exact mem_union_left _ ((CompT11.mem_nodes_cons_t11 a (p ++ u)).mp hn)
        · obtain ⟨j', δ, hcons, hδ⟩ := CompT11.N.mem_leaves_node_t11.mp hl
          obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
          exact mem_union_right _ hδ
      exact ihp hu'

private theorem wordOf_snoc_inj {c : Cut x.V (d - 1 + 1)} {p : SC.Proj.Pos (d - 1)}
    {a b : Fin (d - 1 + 1)} {w1 : List (Fin (d - 1 + 1 + 1))}
    (h1 : CompT11.wordOf c [] (p ++ [a]) = some w1)
    (h2 : CompT11.wordOf c [] (p ++ [b]) = some w1) : a = b := by
  have happ : ∀ (γ : List (Fin (d - 1 + 1 + 1))) (q : SC.Proj.Pos (d - 1)) (k : Fin (d - 1 + 1)),
      CompT11.wordOf c γ (q ++ [k]) =
        (CompT11.wordOf c γ q).bind fun α => (CompT11.slotOf c α k).map fun i => α ++ [i] := by
    intro γ q; induction q generalizing γ with
    | nil => intro k; simp [CompT11.wordOf]; cases CompT11.slotOf c γ k <;> rfl
    | cons j q ih =>
      intro k; simp only [List.cons_append, CompT11.wordOf]
      cases CompT11.slotOf c γ j <;> simp [ih]
  rw [happ] at h1 h2
  obtain ⟨α, hα, hs1⟩ := Option.bind_eq_some_iff.mp h1
  rw [hα, Option.bind_some] at h2
  obtain ⟨i1, hi1, heq1⟩ := Option.map_eq_some_iff.mp hs1
  obtain ⟨i2, hi2, heq2⟩ := Option.map_eq_some_iff.mp h2
  have hieq : i1 = i2 := List.singleton_injective (List.append_cancel_left (heq1.trans heq2.symm))
  subst hieq
  unfold CompT11.slotOf at hi1 hi2
  have hnd : (CompT11.usedL c α).Nodup := (List.nodup_finRange _).filter _
  obtain ⟨ha, hga⟩ := List.getElem?_eq_some_iff.mp hi1
  obtain ⟨hb, hgb⟩ := List.getElem?_eq_some_iff.mp hi2
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hga.trans hgb.symm))

/-- Core K4 chain contradiction: if `1 + lA < natRun v x.t j A`, `k4case2 ≠ .a`, and
`k4case2 = .c → ¬ (k4a <+: z)`, then some chain root `k ≤ lA / L0` has `isRegOf = false`
and `z.take (k * L0) = chainPath J (k * L0)`. -/
private theorem k4_chain_notReg_of_natRun_gt {L0 b0 Bbuf g0 j : ℕ} {ω : ℝ}
    (hL : 1 ≤ L0) (hω : 0 ≤ ω) (hj : j ≤ x.t) (hgj : j + g0 ≤ x.t)
    (hw : x.P.live w)
    {c : Cut x.V (d - 1 + 1)}
    (hcut : IsCut x.P.GS (d - 1 + 1) (D6.vertex x w (j + 1)) (some (D6.vertex x w j)) c)
    {sp : SC.Proj.Pos (d - 1) → Bool}
    {z : SC.Proj.Pos (d - 1)} {A : List x.V}
    (hA : SCShort.armOf (D6.vertex x w j) (CompT11.layLab c) z = some A)
    (hcase_ne_a : SC.Phi.K4.k4case2 L0 b0 Bbuf ω g0 (CompT11.layT c)
      (fun k => D8.nextIdx c (D6.vertex x w (j + 2 + k)) (D8.chain c (D6.vertex x w) j k))
      (fun q => sp q = true) ≠ .a)
    (hnot_below_c : SC.Phi.K4.k4case2 L0 b0 Bbuf ω g0 (CompT11.layT c)
      (fun k => D8.nextIdx c (D6.vertex x w (j + 2 + k)) (D8.chain c (D6.vertex x w) j k))
      (fun q => sp q = true) = .c →
      ¬ (SC.Proj.k4a L0 Bbuf ω g0 (fun k => D8.nextIdx c (D6.vertex x w (j + 2 + k)) (D8.chain c (D6.vertex x w) j k)) <+: z))
    (hrun_gt : 1 + Probe2Layout.la L0 (Probe2Layout.lamK ω g0 Bbuf) < SC.Phi.Filter.natRun (D6.vertex x w) x.t j A) :
    let J := fun k => D8.nextIdx c (D6.vertex x w (j + 2 + k)) (D8.chain c (D6.vertex x w) j k)
    let lA := Probe2Layout.la L0 (Probe2Layout.lamK ω g0 Bbuf)
    SC.Phi.Filter.natRun (D6.vertex x w) x.t j A ≤ z.length + 1 ∧
    SC.Proj.k4a L0 Bbuf ω g0 J <+: z ∧
    ∃ k ≤ lA / L0, SC.Proj.isRegOf L0 b0 (CompT11.layT c) sp (SC.Phi.K4.chainPath J (k * L0)) = false := by
  let v := D6.vertex x w
  let T0 := CompT11.layT c
  let J : ℕ → Fin (d - 1 + 1) := fun k => D8.nextIdx c (v (j + 2 + k)) (D8.chain c v j k)
  let lA := Probe2Layout.la L0 (Probe2Layout.lamK ω g0 Bbuf)
  have hlA_pos : 0 < lA := Nat.pos_of_ne_zero (SC.Phi.K4.k4case2_pos hcase_ne_a)
  have hlam_ge1 : 1 ≤ Probe2Layout.lamK ω g0 Bbuf := by
    by_contra hlt; push Not at hlt
    have hdiv : (Probe2Layout.lamK ω g0 Bbuf - 1) / (L0 : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hfl : ⌊(Probe2Layout.lamK ω g0 Bbuf - 1) / (L0 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    unfold lA Probe2Layout.la at hlA_pos; rw [hfl, mul_zero] at hlA_pos; omega
  have hlA_lt : lA + 1 < g0 := by
    have h1 := (Probe2Layout.la_spec hL hlam_ge1).1
    have h2 : Probe2Layout.lamK ω g0 Bbuf ≤ (g0 : ℝ) - 4 := by
      unfold Probe2Layout.lamK
      have : (1 - ω) * (g0 : ℝ) ≤ (g0 : ℝ) := by nlinarith [(Nat.cast_nonneg g0 : (0 : ℝ) ≤ g0)]
      have : (0 : ℝ) ≤ 4 * (Bbuf : ℝ) := by positivity
      linarith
    have h3 : ((lA + 1 : ℕ) : ℝ) < (g0 : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have hA_len : A.length = z.length + 2 := by
    unfold SCShort.armOf at hA; dsimp only at hA
    cases hm : ((List.range (z.length + 1)).map (fun k => CompT11.layLab c (z.take k))).mapM id with
    | none => rw [hm] at hA; simp at hA
    | some vs => rw [hm] at hA; cases hA; have := (mapM_id_spec _ vs hm).1; simp at this ⊢; omega
  have hA_get : ∀ t (ht : t ≤ z.length), CompT11.layLab c (z.take t) = A[t + 1]? := by
    intro t ht
    unfold SCShort.armOf at hA; dsimp only at hA
    cases hm : ((List.range (z.length + 1)).map (fun k => CompT11.layLab c (z.take k))).mapM id with
    | none => rw [hm] at hA; simp at hA
    | some vs =>
      rw [hm] at hA; cases hA
      have h1 := (mapM_id_spec _ vs hm).2 t
      simp only [List.getElem?_map, List.getElem?_range (by omega : t < z.length + 1),
        Option.map_some, id_eq] at h1
      simp only [List.getElem?_cons_succ]
      cases hvt : vs[t]? with
      | none => simp [hvt] at h1
      | some a => simp [hvt] at h1; exact h1
  have hnat_get : ∀ r ≤ SC.Phi.Filter.natRun v x.t j A, j + r ≤ x.t ∧ (1 ≤ r → A[r]? = some (v (j + r))) := by
    have aux : ∀ (B : List x.V) (k r : ℕ), k ≤ x.t → r ≤ SC.Phi.Filter.natRun v x.t k B →
        k + r ≤ x.t ∧ (1 ≤ r → B[r]? = some (v (k + r))) := by
      intro B; induction B with
      | nil => intro k r hk hr; simp [SC.Phi.Filter.natRun] at hr; subst hr; exact ⟨hk, by omega⟩
      | cons a B ih =>
        intro k r hk hr
        cases B with
        | nil => simp [SC.Phi.Filter.natRun] at hr; subst hr; exact ⟨hk, by omega⟩
        | cons b B' =>
          simp only [SC.Phi.Filter.natRun] at hr
          split_ifs at hr with hc
          · cases r with
            | zero => exact ⟨hk, by omega⟩
            | succ r' =>
              obtain ⟨h1, h2⟩ := ih (k + 1) r' hc.2 (by omega)
              refine ⟨by omega, fun _ => ?_⟩
              cases r' with
              | zero => simp [hc.1]
              | succ r'' => simpa [Nat.add_assoc, Nat.add_comm 1 (r'' + 1)] using h2 (by omega)
          · simp at hr; subst hr; exact ⟨hk, by omega⟩
    exact fun r hr => aux A j r hj hr
  have hnat_le_len : SC.Phi.Filter.natRun v x.t j A ≤ z.length + 1 := by
    have aux : ∀ (B : List x.V) (k : ℕ), SC.Phi.Filter.natRun v x.t k B ≤ B.length - 1 := by
      intro B; induction B with
      | nil => intro _; simp [SC.Phi.Filter.natRun]
      | cons a B ih =>
        intro k; cases B with
        | nil => simp [SC.Phi.Filter.natRun]
        | cons b B' =>
          simp only [SC.Phi.Filter.natRun]; split_ifs
          · have := ih (k + 1); simp at this ⊢; omega
          · simp
    have := aux A j; omega
  have hnat_chain : ∀ t, t + 1 ≤ SC.Phi.Filter.natRun v x.t j A → z.take t = D8.chain c v j t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      cases t with
      | zero => rfl
      | succ t' =>
        have hprev := ih t' (by omega) (by omega)
        have ht_le : t' + 1 ≤ z.length := by omega
        have hcur_lab : CompT11.layLab c (z.take (t' + 1)) = some (v (j + (t' + 2))) := by
          rw [hA_get (t' + 1) ht_le]
          exact (hnat_get (t' + 2) (by omega)).2 (by omega)
        have hstep_z : z.take (t' + 1) = z.take t' ++ [z[t']'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        rw [hstep_z, hprev] at hcur_lab ⊢
        have hcur_lab' : CompT11.layLab c (D8.chain c v j t' ++ [z[t']'(by omega)]) = some (v (j + 2 + t')) := by
          simpa [show j + (t' + 2) = j + 2 + t' by omega] using hcur_lab
        have hsome : ((List.finRange (d - 1 + 1)).find?
            fun k => decide (CompT11.layLab c (D8.chain c v j t' ++ [k]) = some (v (j + 2 + t')))).isSome :=
          List.find?_isSome.mpr ⟨z[t']'(by omega), List.mem_finRange _, decide_eq_true hcur_lab'⟩
        obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hsome
        have hfd := List.find?_some hidx
        have hspec := of_decide_eq_true hfd
        have hidx_eq : idx = z[t']'(by omega) := by
          obtain ⟨δ1, hδ1, hw1, hl1⟩ := CompT11.layLab_word_t11 c hcut.root_mem hspec
          obtain ⟨δ2, hδ2, hw2, hl2⟩ := CompT11.layLab_word_t11 c hcut.root_mem hcur_lab'
          obtain ⟨α1, i1, hwa1, rfl⟩ := wordOf_dropLast (by simp : D8.chain c v j t' ++ [idx] ≠ []) hw1
          have hzt_ne : D8.chain c v j t' ++ [z[t']'(by omega)] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          obtain ⟨α2, i2, hwa2, rfl⟩ := wordOf_dropLast hzt_ne hw2
          rw [List.dropLast_concat] at hwa1 hwa2
          have hα_eq : α1 = α2 := Option.some.inj (hwa1.symm.trans hwa2)
          subst hα_eq
          have hi_eq : i1 = i2 := hcut.kids_inj α1 i1 i2 hδ1 hδ2 (hl1.trans hl2.symm)
          subst hi_eq
          exact wordOf_snoc_inj x hw1 hw2
        simp only [D8.chain, D8.nextIdx, hidx, Option.getD_some, hidx_eq]
  have hcp_len : ∀ k, (SC.Phi.K4.chainPath J k).length = k := fun k => by simp [SC.Phi.K4.chainPath]
  have hz_take_lA : z.take lA = SC.Proj.k4a L0 Bbuf ω g0 J := by
    rw [SC.Proj.k4a, ← chain_eq_chainPath]
    exact hnat_chain lA (by change 1 + lA < SC.Phi.Filter.natRun v x.t j A at hrun_gt; omega)
  have hpref_lA : SC.Proj.k4a L0 Bbuf ω g0 J <+: z := hz_take_lA ▸ List.take_prefix lA z
  refine ⟨hnat_le_len, hpref_lA, ?_⟩
  cases hc : SC.Phi.K4.k4case2 L0 b0 Bbuf ω g0 T0 J (fun q => sp q = true) with
  | a => exact absurd hc hcase_ne_a
  | c => exact absurd hpref_lA (hnot_below_c hc)
  | b =>
    by_contra hall; push Not at hall
    have hallT : ∀ k ≤ lA / L0, SC.Proj.isRegOf L0 b0 T0 sp (SC.Phi.K4.chainPath J (k * L0)) = true :=
      fun k hk => by
        cases h : SC.Proj.isRegOf L0 b0 T0 sp (SC.Phi.K4.chainPath J (k * L0))
        · exfalso; exact hall k hk h
        · rfl
    have hnot_b : ¬ ((∃ k ≤ lA / L0, SC.Phi.K4.notRegAt L0 b0 T0 J k) ∨
        (∃ j' ≤ lA, SC.Phi.K4.exitsAt T0 J j')) := by
      have hreg_mn : ∀ k ≤ lA / L0, ∃ s, T0.sub (SC.Phi.K4.chainPath J (k * L0)) = some s ∧ L0 + b0 + 2 ≤ s.mn := by
        intro k hk
        have hr := hallT k hk
        simp only [SC.Proj.isRegOf, decide_eq_true_eq] at hr
        unfold Layout2.inheritLayout at hr
        obtain ⟨⟨q0, knd0⟩, hq0_f, hmap0⟩ := List.mem_map.mp hr
        have hq0_lay : (q0, knd0) ∈ Layout2.layoutT0 L0 b0 T0 := (List.mem_filter.mp hq0_f).1
        have hlay : (SC.Phi.K4.chainPath J (k * L0), PieceKind.regular) ∈ Layout2.layoutT0 L0 b0 T0 := by
          split_ifs at hmap0
          · cases (Prod.mk.inj hmap0).2
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmap0; exact hq0_lay
        exact layoutAux_regular_sub hlay
      rintro (⟨k, hk, hnr⟩ | ⟨j', hj', hex⟩)
      · obtain ⟨s, hs, hmn⟩ := hreg_mn k hk
        unfold SC.Phi.K4.notRegAt at hnr; rw [hs] at hnr; omega
      · have hqm : j' / L0 ≤ lA / L0 := Nat.div_le_div_right hj'
        obtain ⟨s, hs, hmn⟩ := hreg_mn (j' / L0) hqm
        have hrem : j' % L0 < L0 := Nat.mod_lt j' (by omega)
        have hcp_split : SC.Phi.K4.chainPath J j' =
            SC.Phi.K4.chainPath J (j' / L0 * L0) ++ (SC.Phi.K4.chainPath J j').drop (j' / L0 * L0) := by
          have hle : j' / L0 * L0 ≤ j' := Nat.div_mul_le_self j' L0
          have htk : (SC.Phi.K4.chainPath J j').take (j' / L0 * L0) = SC.Phi.K4.chainPath J (j' / L0 * L0) := by
            simp only [SC.Phi.K4.chainPath, ← List.map_take, List.take_range]; simp [Nat.min_eq_left hle]
          rw [← htk, List.take_append_drop]
        have hnd_j' : SC.Phi.K4.chainPath J j' ∈ SC.Proj.nodes T0 := by
          rw [hcp_split]
          refine node_of_sub_mn hs ?_
          rw [List.length_drop, hcp_len]
          have hdm := Nat.div_add_mod j' L0
          have hmc := Nat.mul_comm L0 (j' / L0)
          omega
        have hsub_ne : ∀ (t : PTree (d - 1)) (p : SC.Proj.Pos (d - 1)),
            p ∈ SC.Proj.nodes t → ∃ c', t.sub p = some (node c') := by
          intro t p; induction p generalizing t with
          | nil => intro hp; cases t with | leaf => simp [SC.Proj.nodes] at hp | node c' => exact ⟨c', rfl⟩
          | cons a p' ihp =>
            intro hp; cases t with
            | leaf => simp [SC.Proj.nodes] at hp
            | node c' => exact ihp (c' a) ((CompT11.mem_nodes_cons_t11 a p').mp hp)
        obtain ⟨c', hc'⟩ := hsub_ne T0 _ hnd_j'
        unfold SC.Phi.K4.exitsAt at hex; rw [hc'] at hex; simp at hex
    unfold SC.Phi.K4.k4case2 at hc
    simp only [show lA ≠ 0 by omega, ↓reduceIte, hnot_b] at hc
    split_ifs at hc
  | d =>
    unfold SC.Phi.K4.k4case2 at hc
    dsimp only at hc
    split_ifs at hc with h1 h2 h3
    obtain ⟨k, hk, hsp⟩ := h3
    refine ⟨k, hk, ?_⟩
    unfold SC.Proj.isRegOf
    rw [decide_eq_false_iff_not]
    intro hmem
    unfold Layout2.inheritLayout at hmem
    obtain ⟨⟨q, knd⟩, hq, hmap⟩ := List.mem_map.mp hmem
    split_ifs at hmap with hsq
    · cases (Prod.mk.inj hmap).2
    · obtain ⟨rfl, _⟩ := Prod.mk.inj hmap
      exact hsq hsp

/-- If `z` has `armOf D.u (layLab D.c) z = some A` and `k4case2 ≠ .a` (and in case `.c`, `¬ k4a <+: z`),
then `natRun v x.t j A ≤ 1 + la + Blast`. -/
theorem k4_natRun_bound {L0 b0 Bbuf g0 j : ℕ} {ω : ℝ}
    (hL : 1 ≤ L0) (hω : 0 ≤ ω) (hj : j ≤ x.t) (hgj : j + g0 ≤ x.t)
    (hw : x.P.live w)
    {c : Cut x.V (d - 1 + 1)}
    (hcut : IsCut x.P.GS (d - 1 + 1) (D6.vertex x w (j + 1)) (some (D6.vertex x w j)) c)
    (hbal : PTree.Balanced 4 (CompT11.layT c))
    {sp st : SC.Proj.Pos (d - 1) → Bool}
    (hstop : SCShort.StopRootsOK L0 b0 (CompT11.layT c) sp)
    {z : SC.Proj.Pos (d - 1)} {A : List x.V}
    (hz : z ∈ SCShort.allPos (SC.Proj.actT b0 (CompT11.layT c) sp st))
    (hA : SCShort.armOf (D6.vertex x w j) (CompT11.layLab c) z = some A)
    (hcase_ne_a : SC.Phi.K4.k4case2 L0 b0 Bbuf ω g0 (CompT11.layT c)
      (fun k => D8.nextIdx c (D6.vertex x w (j + 2 + k)) (D8.chain c (D6.vertex x w) j k))
      (fun q => sp q = true) ≠ .a)
    (hnot_below_c : SC.Phi.K4.k4case2 L0 b0 Bbuf ω g0 (CompT11.layT c)
      (fun k => D8.nextIdx c (D6.vertex x w (j + 2 + k)) (D8.chain c (D6.vertex x w) j k))
      (fun q => sp q = true) = .c →
      ¬ (SC.Proj.k4a L0 Bbuf ω g0 (fun k => D8.nextIdx c (D6.vertex x w (j + 2 + k)) (D8.chain c (D6.vertex x w) j k)) <+: z)) :
    SC.Phi.Filter.natRun (D6.vertex x w) x.t j A ≤
      1 + Probe2Layout.la L0 (Probe2Layout.lamK ω g0 Bbuf) + Probe2Layout.Blast L0 b0 := by
  let v := D6.vertex x w
  let T0 := CompT11.layT c
  let T := SC.Proj.actT b0 T0 sp st
  let J : ℕ → Fin (d - 1 + 1) := fun k => D8.nextIdx c (v (j + 2 + k)) (D8.chain c v j k)
  let lA := Probe2Layout.la L0 (Probe2Layout.lamK ω g0 Bbuf)
  change SC.Phi.Filter.natRun v x.t j A ≤ 1 + lA + Probe2Layout.Blast L0 b0
  by_cases hrun_small : SC.Phi.Filter.natRun v x.t j A ≤ 1 + lA
  · omega
  · push Not at hrun_small
    obtain ⟨hnat_le_len, hpref_lA, hex_nr⟩ :=
      k4_chain_notReg_of_natRun_gt x w hL hω hj hgj hw hcut hA hcase_ne_a hnot_below_c hrun_small
    classical
    let k0 := Nat.find hex_nr
    have hk0_spec := Nat.find_spec hex_nr
    have hk0_le : k0 ≤ lA / L0 := hk0_spec.1
    have hk0_nr : SC.Proj.isRegOf L0 b0 T0 sp (SC.Phi.K4.chainPath J (k0 * L0)) = false := hk0_spec.2
    have hk0_min : ∀ m < k0, SC.Proj.isRegOf L0 b0 T0 sp (SC.Phi.K4.chainPath J (m * L0)) = true := fun m hm => by
      by_contra hF
      have : SC.Proj.isRegOf L0 b0 T0 sp (SC.Phi.K4.chainPath J (m * L0)) = false := by
        cases h : SC.Proj.isRegOf L0 b0 T0 sp (SC.Phi.K4.chainPath J (m * L0)) <;> simp_all
      exact Nat.find_min hex_nr hm ⟨by omega, this⟩
    set r0 := SC.Phi.K4.chainPath J (k0 * L0) with hr0_def
    have hr0_len : r0.length = k0 * L0 := by simp [r0, SC.Phi.K4.chainPath]
    have hr0_le_lA : k0 * L0 ≤ lA := by
      have : lA / L0 * L0 ≤ lA := Nat.div_mul_le_self lA L0
      nlinarith
    have hr0_pref : r0 <+: z := by
      have hmin : min (k0 * L0) (Probe2Layout.la L0 (Probe2Layout.lamK ω g0 Bbuf)) = k0 * L0 :=
        Nat.min_eq_left hr0_le_lA
      have : r0 = (SC.Proj.k4a L0 Bbuf ω g0 J).take (k0 * L0) := by
        simp [r0, SC.Proj.k4a, SC.Phi.K4.chainPath, ← List.map_take, List.take_range, hmin]
      rw [this]; exact (List.take_prefix _ _).trans hpref_lA
    obtain ⟨u, hzu⟩ := hr0_pref
    obtain ⟨s, hs, hulen⟩ := allPos_sub_mx (hzu ▸ hz)
    have hreach_r0 : ∃ k, r0.length = k * L0 ∧ ∀ m < k, SC.Proj.isRegOf L0 b0 T0 sp (r0.take (m * L0)) = true := by
      refine ⟨k0, hr0_len, fun m hm => ?_⟩
      have htk : r0.take (m * L0) = SC.Phi.K4.chainPath J (m * L0) := by
        simp [r0, SC.Phi.K4.chainPath, ← List.map_take, List.take_range, Nat.min_eq_left (by nlinarith : m * L0 ≤ k0 * L0)]
      rw [htk]; exact hk0_min m hm
    have hmx := nonreg_subtree_mx_le hL hbal hstop hreach_r0 hk0_nr hs
    have hzlen : z.length = k0 * L0 + u.length := by rw [← hzu, List.length_append, hr0_len]
    dsimp only [v] at *
    omega

/-- When `A` starts at `v j` and stops following `v` strictly before `x.t`, `SCShort.initNatRun`
coincides with `SC.Phi.Filter.natRun`. -/
theorem initNatRun_eq_natRun {V : Type*} [DecidableEq V] (v : ℕ → V) (N j : ℕ) (A : List V)
    (hhead : A.head? = some (v j))
    (hlt : j + SC.Phi.Filter.natRun v N j A < N) :
    SCShort.initNatRun v j A = SC.Phi.Filter.natRun v N j A := by
  have aux : ∀ (B : List V) (k : ℕ), B.head? = some (v k) →
      k + SC.Phi.Filter.natRun v N k B < N →
      SCShort.initNatRunAux v k B = SC.Phi.Filter.natRun v N k B + 1 := by
    intro B; induction B with
    | nil => intro k h; simp at h
    | cons a B ih =>
      intro k h0 hlt'
      simp only [List.head?_cons, Option.some.injEq] at h0; subst h0
      cases B with
      | nil => simp [SCShort.initNatRunAux, SC.Phi.Filter.natRun]
      | cons b B' =>
        rw [SCShort.initNatRunAux, if_pos rfl]
        unfold SC.Phi.Filter.natRun at hlt' ⊢
        by_cases hbv : b = v (k + 1)
        · subst hbv
          have hk1 : k + 1 ≤ N := by omega
          rw [if_pos ⟨rfl, hk1⟩] at hlt' ⊢
          have hih := ih (k + 1) rfl (by omega)
          rw [hih]; omega
        · have hnot : ¬ (b = v (k + 1) ∧ k + 1 ≤ N) := fun h => hbv h.1
          rw [if_neg hnot, SCShort.initNatRunAux, if_neg hbv]
  unfold SCShort.initNatRun
  rw [aux A j hhead hlt, Nat.add_sub_cancel]

/-- Tight piece-root bound: if `y` has `y.length = k * L0` and EVERY strict ancestor `m * L0` (`m < k`)
is regular, then `natRun v x.t j A ≤ 1 + lA`, hence `(initNatRun v j A : ℝ) + (4 * Bbuf + 4) ≤ (1 - ω) * g0`! -/
theorem k4_pieceRoot_initNatRun_bound {L0 b0 Bbuf g0 j : ℕ} {ω : ℝ}
    (hL : 1 ≤ L0) (hω : 0 ≤ ω) (hj : j ≤ x.t) (hgj : j + g0 ≤ x.t)
    (hw : x.P.live w)
    {c : Cut x.V (d - 1 + 1)}
    (hcut : IsCut x.P.GS (d - 1 + 1) (D6.vertex x w (j + 1)) (some (D6.vertex x w j)) c)
    {sp : SC.Proj.Pos (d - 1) → Bool}
    {y : SC.Proj.Pos (d - 1)} {k : ℕ} {A : List x.V}
    (hylen : y.length = k * L0)
    (hy_reg : ∀ m < k, SC.Proj.isRegOf L0 b0 (CompT11.layT c) sp (y.take (m * L0)) = true)
    (hA : SCShort.armOf (D6.vertex x w j) (CompT11.layLab c) y = some A)
    (hhead : A.head? = some (D6.vertex x w j))
    (hcase_ne_a : SC.Phi.K4.k4case2 L0 b0 Bbuf ω g0 (CompT11.layT c)
      (fun m => D8.nextIdx c (D6.vertex x w (j + 2 + m)) (D8.chain c (D6.vertex x w) j m))
      (fun q => sp q = true) ≠ .a)
    (hnot_below_c : SC.Phi.K4.k4case2 L0 b0 Bbuf ω g0 (CompT11.layT c)
      (fun m => D8.nextIdx c (D6.vertex x w (j + 2 + m)) (D8.chain c (D6.vertex x w) j m))
      (fun q => sp q = true) = .c →
      ¬ (SC.Proj.k4a L0 Bbuf ω g0 (fun m => D8.nextIdx c (D6.vertex x w (j + 2 + m)) (D8.chain c (D6.vertex x w) j m)) <+: y)) :
    (SCShort.initNatRun (D6.vertex x w) j A : ℝ) + (4 * Bbuf + 4 : ℝ) ≤ (1 - ω) * g0 := by
  let lA := Probe2Layout.la L0 (Probe2Layout.lamK ω g0 Bbuf)
  have hlA_pos : 0 < lA := Nat.pos_of_ne_zero (SC.Phi.K4.k4case2_pos hcase_ne_a)
  have hlam_ge1 : 1 ≤ Probe2Layout.lamK ω g0 Bbuf := by
    by_contra hlt; push Not at hlt
    have hdiv : (Probe2Layout.lamK ω g0 Bbuf - 1) / (L0 : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hfl : ⌊(Probe2Layout.lamK ω g0 Bbuf - 1) / (L0 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    unfold lA Probe2Layout.la at hlA_pos; rw [hfl, mul_zero] at hlA_pos; omega
  have hlA_lt : lA + 1 < g0 := by
    have h1 := (Probe2Layout.la_spec hL hlam_ge1).1
    have h2 : Probe2Layout.lamK ω g0 Bbuf ≤ (g0 : ℝ) - 4 := by
      unfold Probe2Layout.lamK
      have : (1 - ω) * (g0 : ℝ) ≤ (g0 : ℝ) := by nlinarith [(Nat.cast_nonneg g0 : (0 : ℝ) ≤ g0)]
      have : (0 : ℝ) ≤ 4 * (Bbuf : ℝ) := by positivity
      linarith
    have h3 : ((lA + 1 : ℕ) : ℝ) < (g0 : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have hnat_le : SC.Phi.Filter.natRun (D6.vertex x w) x.t j A ≤ 1 + lA := by
    by_contra hgt; push Not at hgt
    obtain ⟨hle_len, hpref_lA, k0, hk0_le, hk0_nr⟩ :=
      k4_chain_notReg_of_natRun_gt x w hL hω hj hgj hw hcut hA hcase_ne_a hnot_below_c hgt
    have hk0_mul : k0 * L0 ≤ lA := by
      have := Nat.div_mul_le_self lA L0; nlinarith
    have hk0_lt : k0 < k := by
      have : lA < k * L0 := by omega
      nlinarith
    have htk : y.take (k0 * L0) = SC.Phi.K4.chainPath
        (fun m => D8.nextIdx c (D6.vertex x w (j + 2 + m)) (D8.chain c (D6.vertex x w) j m)) (k0 * L0) := by
      obtain ⟨t, ht⟩ := hpref_lA
      have hlen_k4a : (SC.Proj.k4a L0 Bbuf ω g0
          (fun m => D8.nextIdx c (D6.vertex x w (j + 2 + m)) (D8.chain c (D6.vertex x w) j m))).length = lA := by
        simp [SC.Proj.k4a, SC.Phi.K4.chainPath, lA]
      have hmin : min (k0 * L0) (Probe2Layout.la L0 (Probe2Layout.lamK ω g0 Bbuf)) = k0 * L0 :=
        Nat.min_eq_left hk0_mul
      rw [← ht, List.take_append_of_le_length (by omega)]
      simp [SC.Proj.k4a, SC.Phi.K4.chainPath, ← List.map_take, List.take_range, hmin]
    have hreg := hy_reg k0 hk0_lt
    rw [htk, hk0_nr] at hreg; cases hreg
  have hinit := initNatRun_eq_natRun (D6.vertex x w) x.t j A hhead (by omega)
  rw [hinit]
  have hspec := (Probe2Layout.la_spec hL hlam_ge1).1
  have hcast : (SC.Phi.Filter.natRun (D6.vertex x w) x.t j A : ℝ) ≤ (lA : ℝ) + 1 := by
    exact_mod_cast (show SC.Phi.Filter.natRun (D6.vertex x w) x.t j A ≤ lA + 1 by omega)
  dsimp only [lA, Probe2Layout.lamK] at hcast hspec
  linarith

/-- Bridge from `SCShort.IsWitness` to `D8.witness` on a live path. -/
theorem witness_of_isWitness (hw : x.P.live w) {req : D8.Request x}
    (hpath : req.path = w) {i o : ℕ} (hi : i ≤ x.t) (ho : o ≤ x.t)
    (hpos : req.inc.1.pos = i)
    (hDu : (D8.tree x req).u = D6.vertex x w i)
    (hR : SC.Proj.Realize x.P.GS (D6.vertex x w i) (D8.T0D (D8.tree x req)))
    (hRlab : hR.lab = CompT11.layLab (D8.tree x req).c)
    {z : SC.Proj.Pos (d - 1)}
    (hwit : SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) L.block.deltaZ1 i hR z o) :
    D8.witness L x req z (D6.vertex x w o) := by
  let v := D6.vertex x w
  obtain ⟨_, A, hA, ho_ne, hwalk, hnd, hhd, hlen, hprev, wy, dg, hlast, hed, hdg, hBne⟩ := hwit
  rw [hRlab] at hA
  refine ⟨A, by rw [hDu]; exact hA, ?_⟩
  have hinj := (SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)).2.2.1
  have hgeo := geodesic_isGeoMap x
  have hreach_wy : x.P.GS.Reachable wy (v o) :=
    SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [hed]; exact ENat.natCast_ne_top dg)
  have hgeop := hgeo wy (v o) hreach_wy
  have hcj := SCShort.cancel_join x.P.GS A (D8.geodesic x wy (v o)) (v i) wy (v o)
    hwalk hnd hhd hlast hgeop.1 hgeop.2.2.2.2 hgeop.2.1 hgeop.2.2.1
  have hBlast : (SCShort.cancelJoin A (D8.geodesic x wy (v o))).2.getLast? = some (v o) := hcj.2.2.2.2.2.1
  have hbb_last : ∀ a b, (SCShort.bbSeg v a b).getLast? = some (v b) := by
    intro a b; unfold SCShort.bbSeg
    split_ifs with hle
    · rw [List.getLast?_map, List.getLast?_eq_getElem?, List.length_range]
      simp [List.getElem?_range (by omega : b - a < b - a + 1), Nat.add_sub_of_le hle]
    · rw [List.getLast?_map, List.getLast?_eq_getElem?, List.length_range]
      simp [List.getElem?_range (by omega : a - b < a - b + 1), Nat.sub_sub_self (by omega : b ≤ a)]
  have hA_last_getD : A.getLast?.getD (v i) = wy := by rw [hlast]; rfl
  unfold D8.nonnatural
  rw [hpath, hpos]
  refine ⟨fun heq => ho_ne (hinj o i ho hi heq), hwalk.2, hnd, hhd, hlen, hprev,
    ⟨dg, by rw [hA_last_getD]; exact hed, by simpa using hdg⟩, ?_, ?_⟩
  · intro hn heq
    rw [hA_last_getD] at hn heq
    have hlo := hBlast.symm.trans ((congrArg List.getLast? heq).trans (hbb_last i (i - _)))
    have ho_eq : o = i - ((SCShort.cancelJoin A (D8.geodesic x wy (v o))).2.length - 1) :=
      hinj o _ ho (by omega) (Option.some.inj hlo)
    rw [← ho_eq] at heq; exact hBne heq
  · intro hn heq
    rw [hA_last_getD] at hn heq
    have hlo := hBlast.symm.trans ((congrArg List.getLast? heq).trans (hbb_last i (i + _)))
    have ho_eq : o = i + ((SCShort.cancelJoin A (D8.geodesic x wy (v o))).2.length - 1) :=
      hinj o _ ho hn (Option.some.inj hlo)
    rw [← ho_eq] at heq; exact hBne heq

theorem stoppedFn_eq_true_iff {n L0 b0 : ℕ} {T0 : PTree n} {W θ : SC.Proj.Pos n → ℝ} {r : SC.Proj.Pos n} :
    SCShort.stoppedFn L0 b0 T0 W θ r = true ↔ r ∈ SCShort.stopSet L0 b0 T0 W θ := by
  classical
  simp [SCShort.stoppedFn]

theorem stoppedFn_stopRootsOK {n L0 b0 : ℕ} (T0 : PTree n) (W θ : SC.Proj.Pos n → ℝ) :
    SCShort.StopRootsOK L0 b0 T0 (SCShort.stoppedFn L0 b0 T0 W θ) := by
  classical
  intro r hr
  have hr0 := stoppedFn_eq_true_iff.mp hr
  unfold SCShort.stopSet at hr0
  have hr' : r ∈ SCShort.regRootsT0 L0 b0 T0 := (mem_filter.mp hr0).1
  unfold SCShort.regRootsT0 at hr'
  obtain ⟨⟨q, knd⟩, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr')
  obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq
  cases knd <;> simp at hq2; exact hq1

theorem leaf_parent_mem_nodes {t : PTree (d - 1)} {p : SC.Proj.Pos (d - 1)} {a : Fin (d - 1 + 1)}
    (h : p ++ [a] ∈ SC.Proj.leaves t) : p ∈ SC.Proj.nodes t := by
  induction t generalizing p with
  | leaf => simp [SC.Proj.leaves] at h
  | node c' ih =>
    cases p with
    | nil => exact CompT11.nil_mem_nodes_node_t11 c'
    | cons b p' =>
      obtain ⟨j', δ, hcons, hδ⟩ := CompT11.N.mem_leaves_node_t11.mp h
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
      exact (CompT11.mem_nodes_cons_t11 b p').mpr (ih b hδ)

theorem isRegOf_mem_layoutT0 {L0 b0 : ℕ} {T0 : PTree (d - 1)} {sp : SC.Proj.Pos (d - 1) → Bool}
    {q : SC.Proj.Pos (d - 1)} (h : SC.Proj.isRegOf L0 b0 T0 sp q = true) :
    (q, PieceKind.regular) ∈ Layout2.layoutT0 L0 b0 T0 := by
  have hinh : (q, PieceKind.regular) ∈ Layout2.inheritLayout (Layout2.layoutT0 L0 b0 T0) sp :=
    of_decide_eq_true h
  unfold Layout2.inheritLayout at hinh
  obtain ⟨⟨q0, knd0⟩, hq0_f, hmap0⟩ := List.mem_map.mp hinh
  split_ifs at hmap0
  · cases (Prod.mk.inj hmap0).2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmap0; exact (List.mem_filter.mp hq0_f).1

theorem allPos_promAt_sub (t : PTree (d - 1)) (u_st : SC.Proj.Pos (d - 1) → Bool) :
    SCShort.allPos (SC.Proj.promAt t u_st) ⊆ SCShort.allPos t := by
  induction t generalizing u_st with
  | leaf => simp [SC.Proj.promAt]
  | node c' ih =>
    unfold SC.Proj.promAt; split_ifs
    · intro p hp; simp only [SCShort.allPos, SC.Proj.nodes, SC.Proj.leaves, mem_union,
        mem_singleton, notMem_empty, false_or] at hp
      subst hp; exact mem_union_left _ (CompT11.nil_mem_nodes_node_t11 c')
    · intro p hp; rcases mem_union.mp hp with hn | hl
      · rcases mem_insert.mp hn with rfl | hn'
        · exact mem_union_left _ (CompT11.nil_mem_nodes_node_t11 c')
        · obtain ⟨i1, _, hp'⟩ := mem_biUnion.mp hn'
          obtain ⟨q1, hq1, rfl⟩ := mem_image.mp hp'
          rcases mem_union.mp (ih i1 _ (mem_union_left _ hq1)) with h1 | h2
          · exact mem_union_left _ ((CompT11.mem_nodes_cons_t11 i1 q1).mpr h1)
          · exact mem_union_right _ (CompT11.N.mem_leaves_node_t11.mpr ⟨i1, q1, rfl, h2⟩)
      · obtain ⟨i1, q1, rfl, hq1⟩ := CompT11.N.mem_leaves_node_t11.mp hl
        rcases mem_union.mp (ih i1 _ (mem_union_right _ hq1)) with h1 | h2
        · exact mem_union_left _ ((CompT11.mem_nodes_cons_t11 i1 q1).mpr h1)
        · exact mem_union_right _ (CompT11.N.mem_leaves_node_t11.mpr ⟨i1, q1, rfl, h2⟩)

theorem bareVtx_succ_slot_eq_pub (w : Word d x.t) (hw : x.P.live w) {j : ℕ} (hjlt : j < x.t) :
    x.P.slots (D6.vertex x w j) (if j = 0 then none else some (D6.vertex x w (j - 1)))
      (AH.N.RD8S.slotL (letterAt w ⟨j, hjlt⟩)) = some (D6.vertex x w (j + 1)) :=
  bareVtx_succ_slot_eq x w hw hjlt

end K4AndG9

end CritFPTAS.CA1V2J.P7.altAgy
