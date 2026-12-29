import CritFPTAS.CA1V2_P16K3_ShortForm

/-! Cover estimate for arbitrary allowed correction terms of one short block. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ShortForm
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open ConcreteC (vEnc vDec)
open altAgy altAgy.W2 altAgyR2
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
variable {d m : ℕ}

theorem cover_norm (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    (y : Ω (plan hd Q ε h) p x)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hfp : D4.filterPair (plan hd Q ε h) x w I.recd I.recd)
    (hopt : isOptPart (plan hd Q ε h) p x I) (hshort : HasShort I)
    {r : ℕ} (hr_eq : (I.recd.base.rows.getLast?.map fun q => (D4.mainLeg q).length - 1) = some r) :
    let L₀ := plan hd Q ε h
    ‖D8.coverFactor L₀ p x w y I‖ ≤
      SCAn.A20.a20C (D6.Grid L₀ p x).ε0 *
        Real.exp ((D0.small hd ε / 2) * (((I.recd.base.pad L₀.block.toV1).card + r + 2 : ℕ) : ℝ)) := by
  classical
  dsimp only
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := two_le_plan_g hd Q ε h
  obtain ⟨_, b, v, j, fr, _, q_back, path, _, _, _, _, _, z,
    hbs, hhist, hbt, hvst, hterm_I, _, _, htm, _, _, hrows, hfr, _, _, _, _,
    hqb_phys, _, _, _, _, hqb_legs, hqb_leg, _, _, _, _, _, _, _, hIeq, _⟩ :=
    part_structure hd L₀ p x hr hg w hidx hsp hdec hfp hopt hshort
  set s := I.recd.base.tslot
  have hr_path : r = path.length - 1 := by
    have hrl : I.recd.base.rows = fr.map Prod.fst ++ [q_back.1] := by
      rw [hIeq, emit_nil_recd]; simp [D4.project]
    rw [hrl, List.getLast?_append_of_ne_nil _ (by simp)] at hr_eq
    have h1 : (D4.mainLeg q_back.1).length - 1 = r := by simpa using hr_eq
    rw [hqb_leg, List.length_map] at h1
    exact h1.symm
  -- Only the stretch declaration is charged via a static forecast placement.
  let plain := fun q : D4.Inc d => ({ q.1 with term := .static }, q.2)
  let front := fr.map plain
  have hfa_front : List.Forall₂ (fun q ij => ∃ hi : ij.1 < x.t,
          q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop))
        front (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])) := by
    unfold front
    rw [List.forall₂_map_left_iff]
    refine hfr.imp fun q ij hq => ?_
    obtain ⟨hi, he, hu⟩ := hq
    refine ⟨hi, ?_⟩
    rw [he]
    rcases hu with hc | ⟨r, _, hc⟩ <;> rw [hc] <;> rfl
  set qb_stat : D4.Inc d := D4.annotate j none (D4.vacant j s .fore)
  set F_stat : D4.Frame d x.t := ⟨I.hist, D4.project (D4.skeleton p.R I.hist s) (front ++ [qb_stat])⟩
  set I_stat : Part d x.t := D4.emit L₀ x w [] F_stat
  have hrec_s : I_stat.recd = F_stat.recd := emit_nil_recd L₀ x w F_stat
  have hrec_I : I.recd = D4.project (D4.skeleton p.R I.hist s) (fr ++ [q_back]) := by
    conv_lhs => rw [hIeq]; exact emit_nil_recd L₀ x w _
  have hstat_impl : I_stat.recd.base.implicitShape = true := by
    have htk : I_stat.recd.base.tkind = .D := by
      rw [hrec_s]; simp [F_stat, D4.project, D4.skeleton, hterm_I, D4.kind, kindOf, hvst]
    have hdec0 : I_stat.recd.base.dec = 0 := by
      rw [hrec_s]; simp [F_stat, D4.project, D4.skeleton, D4.added, hterm_I]
    have haux0 : I_stat.recd.base.aux = 0 := by
      rw [hrec_s]
      change (((front ++ [qb_stat]).map Prod.fst).map D4.auxGrade).sum = 0
      rw [List.sum_eq_zero_iff]
      intro n hn
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hn
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
      rcases List.mem_append.mp hq with hqf | hqb
      · obtain ⟨_, _, _, rfl⟩ := forall2_mem_left'' hfa_front hqf; rfl
      · rcases List.mem_singleton.mp hqb with rfl; rfl
    have hall : I_stat.recd.base.rows.all RowD.isStatic = true := by
      rw [hrec_s, List.all_eq_true]
      intro r' hr'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
      rcases List.mem_append.mp hq with hqf | hqb
      · obtain ⟨_, _, _, rfl⟩ := forall2_mem_left'' hfa_front hqf; rfl
      · rcases List.mem_singleton.mp hqb with rfl; rfl
    unfold IRec.implicitShape; simp [htk, hall, hdec0, haux0]
  have hstat_split : [I_stat] ∈ split L₀ p x (P21.Path.replayAt L₀ p x ∅ idx) := by
    have hdec_s : [I_stat] ∈ D4.decorate L₀ p x w [I.hist] := by
      refine (decorate_single_optFore_iff L₀ p x w I.hist I_stat ?_).mpr ⟨F_stat, ?_, rfl⟩
      · intro q hq
        have hrows_s : D4.rows I_stat.recd = front ++ [qb_stat] := hrec_s ▸ rows_project_eq'
        rw [hrows_s] at hq
        rcases List.mem_append.mp hq with hqf | hqb
        · obtain ⟨_, _, _, rfl⟩ := forall2_mem_left'' hfa_front hqf
          exact ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
        · rcases List.mem_singleton.mp hqb with rfl
          exact ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · unfold D4.frames
        refine List.mem_flatMap.mpr ⟨s, ?_, List.mem_flatMap.mpr ⟨front, ?_, List.mem_map.mpr ⟨[qb_stat], ?_, rfl⟩⟩⟩
        · unfold D4.slots
          have : D4.kind (D4.terminal I.hist) = .D := by simp [hterm_I, D4.kind, kindOf, hvst]
          rw [if_pos this]; exact List.mem_finRange s
        · rw [mem_product_iff_forall₂']
          unfold D4.stopMenus; rw [List.forall₂_map_right_iff]
          have hsk_sp : (D4.skeleton p.R I.hist s).strPiv = I.recd.base.strPiv := by rw [hrec_I]; rfl
          have hsk_tm : (D4.skeleton p.R I.hist s).tmark = j := by rw [← htm, hrec_I]; rfl
          rw [hsk_sp, hsk_tm]
          exact hfa_front.imp fun q ij ⟨hi, hq⟩ => ((stopped_mem_optFore_iff L₀ x w hi q).mpr hq).1
        · unfold D4.terminalRows; rw [hterm_I]; dsimp only; rw [hvst]
          exact List.mem_map.mpr ⟨qb_stat, ((atSlot_mem_optFore_iff L₀ x w j s qb_stat).mpr (Or.inl rfl)).1, rfl⟩
    have hlay_s : P21.Occurrence.Layout L₀ p (P21.Path.replayAt L₀ p x ∅ idx) [b] [I_stat] := by
      unfold P21.Occurrence.Layout; simp [I_stat, F_stat, D4.emit, hhist]
    exact P21.Occurrence.split_of_nonempty (fun n hn => by simp at hn) ⟨idx, hidx, hbs⟩ hlay_s
      (by simp) (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w,
        List.mem_toFinset.mpr (by simpa [List.map_singleton, show I_stat.hist = I.hist from rfl] using hdec_s)⟩)
  have hpad_eq : I_stat.recd.base.pad L₀.block.toV1 = I.recd.base.pad L₀.block.toV1 := by
    rw [hrec_s, hrec_I]; simp only [F_stat, D4.project, IRec.pad, IRec.first, IRec.last]
  have ha_inv := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg
    (P12.altCodex.final_at hidx)).1
  have hstat_vol := (P6.split_bounds hd Q ε h p x w I_stat ha_inv hstat_split hstat_impl).1
  rw [hpad_eq] at hstat_vol
  -- Bound `Outer.demands L₀ x w I ≤ 1`
  have hdem_le : Outer.demands L₀ x w I ≤ 1 := by
    rw [Outer.service, hterm_I]
    have hrl : I.recd.base.rows = fr.map Prod.fst ++ [q_back.1] := by
      rw [hIeq, emit_nil_recd]; simp [D4.project]
    rw [hrl, List.filterMap_append]
    have hfnil : (fr.map Prod.fst).filterMap (D4.tagOf x) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro r' hr'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨_, _, _, he, _⟩ := forall2_mem_left'' hfr hq
      rw [he]; rfl
    rw [hfnil, List.nil_append]
    exact (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (by simp))
  -- Bound `Outer.volume L₀ x w I ≤ L₀.Ctag * (pad.card + r + 2)`
  have hvol_le : (Outer.volume L₀ x w I : ℝ) ≤
      L₀.Ctag * (((I.recd.base.pad L₀.block.toV1).card + r + 2 : ℕ) : ℝ) := by
    -- Split `declarations L₀ x w I.hist I.recd` into stretch + terminal
    have hstr_card_le : ∀ D_str ∈ (match I.recd.base.strPiv with
        | [] => []
        | i :: _ => [(⟨I.recd.base.tmark, Nat.pair I.recd.base.tmark 0,
            decide (I.recd.base.tkind = OKind.wall), true, [0, i, I.recd.base.tmark],
            D4.stretchFaces L₀ x w ((firstOfWord I.recd.rx I.recd.base.tmark).map (RowX.rid))
              i I.recd.base.tmark,
            ∅⟩ : D4.Declaration x.V)]),
        (D_str.tags.2.card : ℝ) ≤ L₀.Ctag * ((I.recd.base.pad L₀.block.toV1).card : ℝ) := by
      intro D_str hD_str
      cases hsp' : I.recd.base.strPiv with
      | nil => rw [hsp'] at hD_str; cases hD_str
      | cons i rest =>
        rw [hsp'] at hD_str
        rcases List.mem_singleton.mp hD_str with rfl
        -- The stretch declaration of `I_stat` has the EXACT SAME `tags.2`!
        have hsp_s : I_stat.recd.base.strPiv = i :: rest := by rw [hrec_s, ← hsp', hrec_I]; rfl
        have htm_s : I_stat.recd.base.tmark = I.recd.base.tmark := by rw [hrec_s, hrec_I]; rfl
        have hfaces_tags : ∀ rcv₁ rcv₂,
            ((D4.stretchFaces L₀ x w rcv₁ i I.recd.base.tmark).map (·.tags)) =
              ((D4.stretchFaces L₀ x w rcv₂ i I.recd.base.tmark).map (·.tags)) := fun rcv₁ rcv₂ => by
          unfold D4.stretchFaces
          simp only [List.map_append, List.map_map, Function.comp_def]
        have hwhole_eq : (⟨I.recd.base.tmark, Nat.pair I.recd.base.tmark 0,
            decide (I.recd.base.tkind = OKind.wall), true, [0, i, I.recd.base.tmark],
            D4.stretchFaces L₀ x w ((firstOfWord I.recd.rx I.recd.base.tmark).map (RowX.rid))
              i I.recd.base.tmark,
            ∅⟩ : D4.Declaration x.V).tags.2 =
          (⟨I_stat.recd.base.tmark, Nat.pair I_stat.recd.base.tmark 0,
            decide (I_stat.recd.base.tkind = OKind.wall), true, [0, i, I_stat.recd.base.tmark],
            D4.stretchFaces L₀ x w ((firstOfWord I_stat.recd.rx I_stat.recd.base.tmark).map (RowX.rid))
              i I_stat.recd.base.tmark,
            ∅⟩ : D4.Declaration x.V).tags.2 := by
          unfold D4.Declaration.tags D4.Declaration.whole
          rw [htm_s]
          simp only [hfaces_tags ((firstOfWord I.recd.rx I.recd.base.tmark).map RowX.rid)
            ((firstOfWord I_stat.recd.rx I.recd.base.tmark).map RowX.rid)]
        have hle_stat : (⟨I_stat.recd.base.tmark, Nat.pair I_stat.recd.base.tmark 0,
            decide (I_stat.recd.base.tkind = OKind.wall), true, [0, i, I_stat.recd.base.tmark],
            D4.stretchFaces L₀ x w ((firstOfWord I_stat.recd.rx I_stat.recd.base.tmark).map (RowX.rid))
              i I_stat.recd.base.tmark,
            ∅⟩ : D4.Declaration x.V).tags.2.card ≤
            ((tags L₀ x w I_stat).map fun e => e.2.card).sum := by
          unfold tags D4.tagSets D4.declarations
          have hhi_s : I_stat.hist = I.hist := rfl
          rw [hhi_s, hterm_I, hsp_s]
          simp only [List.cons_append, List.nil_append, List.map_cons, List.sum_cons]
          exact Nat.le_add_right _ _
        rw [hwhole_eq]
        refine (Nat.cast_le.mpr hle_stat).trans ?_
        simpa only [L₀, Nat.cast_list_sum, List.map_map, Function.comp_def] using hstat_vol
    -- Bound terminal declaration of `I`: `term_decl.tags.2.card ≤ (r + 2) * L₀.Ctag`
    have hterm_card_le :
        ((⟨I.recd.base.tmark, Nat.pair I.recd.base.tmark 1,
          decide (I.recd.base.tkind = OKind.wall), false, [1, v.s, v.e],
          D4.terminalFaces L₀ x w I.recd,
          (I.recd.base.rows.filterMap (D4.tagOf x)).toFinset⟩ : D4.Declaration x.V).tags.2.card : ℝ) ≤
        L₀.Ctag * ((r + 2 : ℕ) : ℝ) := by
      have htf_eq : D4.terminalFaces L₀ x w I.recd = D4.rowFaces L₀ x w q_back := by
        unfold D4.terminalFaces
        rw [hopt.1, List.append_nil, hrows, List.flatMap_append, List.flatMap_singleton]
        have hfnil : fr.flatMap (D4.rowFaces L₀ x w) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro q hq
          obtain ⟨_, _, _, he, _⟩ := forall2_mem_left'' hfr hq
          rw [he]; rfl
        rw [hfnil, List.nil_append]
      have hrf_len : (D4.rowFaces L₀ x w q_back).length ≤ r + 2 := by
        unfold D4.rowFaces
        dsimp only
        rw [hqb_phys, hqb_legs]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
          List.length_map, List.length_range', List.length_map]
        have hopt_le : ((D4.tagOf x q_back.1).map fun a =>
            (⟨{a}, q_back.1.pos, false, false, some q_back.2.rid,
              ([path.map vEnc]).head?.getD [vEnc (SCB25.bareVtx x.P w q_back.1.pos)]⟩ : D4.Face x.V)).toList.length ≤ 1 := by
          cases D4.tagOf x q_back.1 <;> simp
        omega
      have hrf_each : ∀ f ∈ D4.rowFaces L₀ x w q_back,
          f.tags.card ≤ 3 * (d + 2) * d ^ L₀.block.Dc * (D0.roles d + 1) := by
        intro f hf
        unfold D4.rowFaces at hf; dsimp only at hf
        rw [hqb_phys, hqb_legs] at hf
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
          List.mem_map, List.mem_range'_1] at hf
        have hd1 : 1 ≤ d := by omega
        have hcap_le : 3 * d ^ (L₀.block.Dc - 1) ≤ 3 * (d + 2) * d ^ L₀.block.Dc * (D0.roles d + 1) := by
          have h1 : d ^ (L₀.block.Dc - 1) ≤ d ^ L₀.block.Dc :=
            Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
          have h2 : 3 * d ^ (L₀.block.Dc - 1) ≤ 3 * (d + 2) * d ^ L₀.block.Dc := by
            calc 3 * d ^ (L₀.block.Dc - 1) ≤ 3 * d ^ L₀.block.Dc := Nat.mul_le_mul_left 3 h1
              _ ≤ 3 * (d + 2) * d ^ L₀.block.Dc := by
                rw [mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left _ (by omega))
          exact h2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        rcases hf with ⟨k', _, rfl⟩ | h2
        · refine Finset.card_image_le.trans ?_
          simp only [SC.Cover.declBalls, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            singleton_biUnion]
          exact (SCArms.N.geo_cnt_ball_card hd (fun u => x.P.GS_degree_le u) _ (L₀.block.Dc - 1)).trans hcap_le
        · cases htg : D4.tagOf x q_back.1 with
          | none => simp [htg] at h2
          | some a =>
            simp only [htg, Option.map_some, Option.toList_some, List.mem_singleton] at h2
            subst h2
            rw [card_singleton]
            have hd0 : 0 < d := by omega
            exact (show 1 ≤ 3 * d ^ (L₀.block.Dc - 1) from Nat.one_le_iff_ne_zero.mpr (by positivity)).trans hcap_le
      have hcard_nat : (⟨I.recd.base.tmark, Nat.pair I.recd.base.tmark 1,
          decide (I.recd.base.tkind = OKind.wall), false, [1, v.s, v.e],
          D4.terminalFaces L₀ x w I.recd,
          (I.recd.base.rows.filterMap (D4.tagOf x)).toFinset⟩ : D4.Declaration x.V).tags.2.card ≤
          (r + 2) * (3 * (d + 2) * d ^ L₀.block.Dc * (D0.roles d + 1)) := by
        refine (card_le_card sdiff_subset).trans ?_
        unfold D4.Declaration.whole
        rw [htf_eq]
        refine (card_biUnion_le_card_mul _ _ (3 * (d + 2) * d ^ L₀.block.Dc * (D0.roles d + 1)) ?_).trans
          (Nat.mul_le_mul_right _ ?_)
        · intro S hS
          obtain ⟨f, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
          exact hrf_each f hm
        · exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hrf_len)
      have hCtag_eq : ((3 * (d + 2) * d ^ L₀.block.Dc * (D0.roles d + 1) : ℕ) : ℝ) = L₀.Ctag := by
        change ((3 * (d + 2) * d ^ D0.disp d (D0.small hd ε) * (D0.roles d + 1) : ℕ) : ℝ) =
          D0.tagPrice d (D0.small hd ε)
        unfold D0.tagPrice; push_cast; ring
      have hcr := Nat.cast_le (α := ℝ) |>.mpr hcard_nat
      rw [Nat.cast_mul, hCtag_eq, mul_comm] at hcr
      exact hcr
    unfold Outer.volume tags D4.tagSets D4.declarations
    dsimp only
    rw [hterm_I, List.map_append, List.map_append, List.sum_append, Nat.cast_add]
    have hfront_sum : (((match I.recd.base.strPiv with
        | [] => []
        | i :: _ => [(⟨I.recd.base.tmark, Nat.pair I.recd.base.tmark 0,
            decide (I.recd.base.tkind = OKind.wall), true, [0, i, I.recd.base.tmark],
            D4.stretchFaces L₀ x w ((firstOfWord I.recd.rx I.recd.base.tmark).map (RowX.rid))
              i I.recd.base.tmark,
            ∅⟩ : D4.Declaration x.V)]).map D4.Declaration.tags).map fun e : Finset (Key x.V) × Finset (Key x.V) => e.2.card).sum ≤
        L₀.Ctag * ((I.recd.base.pad L₀.block.toV1).card : ℝ) := by
      cases hsp' : I.recd.base.strPiv with
      | nil =>
        simp only [List.map_nil, List.sum_nil, Nat.cast_zero]
        exact mul_nonneg (D0.tagPrice_pos hd _).le (Nat.cast_nonneg _)
      | cons i rest =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact hstr_card_le _ (by rw [hsp']; exact List.mem_cons_self)
    have hback_sum : ((((((⟨I.recd.base.tmark, Nat.pair I.recd.base.tmark 1,
        decide (I.recd.base.tkind = OKind.wall), false, [1, v.s, v.e],
        D4.terminalFaces L₀ x w I.recd,
        (I.recd.base.rows.filterMap (D4.tagOf x)).toFinset⟩ : D4.Declaration x.V) :: []).map
        D4.Declaration.tags).map fun e => e.2.card).sum : ℕ) : ℝ) ≤ L₀.Ctag * ((r + 2 : ℕ) : ℝ) := by
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hterm_card_le
    calc _ ≤ L₀.Ctag * ((I.recd.base.pad L₀.block.toV1).card : ℝ) + L₀.Ctag * ((r + 2 : ℕ) : ℝ) :=
          add_le_add hfront_sum hback_sum
      _ = L₀.Ctag * (((I.recd.base.pad L₀.block.toV1).card + r + 2 : ℕ) : ℝ) := by push_cast; ring
  have hε0_pos := Outer.eps_pos hd Q ε h p x
  have hcov := Outer.cover L₀ p x w hε0_pos y I
  have ha20_ge : 1 ≤ SCAn.A20.a20C (D6.Grid L₀ p x).ε0 := SCAn.A20.one_le_a20C hε0_pos
  have ha20_pow : (SCAn.A20.a20C (D6.Grid L₀ p x).ε0) ^ Outer.demands L₀ x w I ≤
      SCAn.A20.a20C (D6.Grid L₀ p x).ε0 := by
    calc _ ≤ (SCAn.A20.a20C (D6.Grid L₀ p x).ε0) ^ 1 := pow_le_pow_right₀ ha20_ge hdem_le
      _ = _ := pow_one _
  have hCtag : 0 < L₀.Ctag := D0.tagPrice_pos hd _
  have hε0_eq : (D6.Grid L₀ p x).ε0 = D0.small hd ε / (2 * L₀.Ctag) := rfl
  have hexp_le : Real.exp ((D6.Grid L₀ p x).ε0 * (Outer.volume L₀ x w I : ℝ)) ≤
      Real.exp ((D0.small hd ε / 2) * (((I.recd.base.pad L₀.block.toV1).card + r + 2 : ℕ) : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [hε0_eq]
    calc (D0.small hd ε / (2 * L₀.Ctag)) * (Outer.volume L₀ x w I : ℝ)
        ≤ (D0.small hd ε / (2 * L₀.Ctag)) *
            (L₀.Ctag * (((I.recd.base.pad L₀.block.toV1).card + r + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hvol_le (div_nonneg (D0.small_pos hd h).le (by positivity))
      _ = (D0.small hd ε / 2) * (((I.recd.base.pad L₀.block.toV1).card + r + 2 : ℕ) : ℝ) := by
          generalize (((I.recd.base.pad L₀.block.toV1).card + r + 2 : ℕ) : ℝ) = B
          suffices ∀ a b c : ℝ, 0 < c → a / (2 * c) * (c * b) = a / 2 * b from
            this _ _ _ hCtag
          intro a b c hc
          field_simp
  exact hcov.trans (mul_le_mul ha20_pow hexp_le (Real.exp_pos _).le (zero_le_one.trans ha20_ge))

end CritFPTAS.CA1V2J.P16.P16K3.ShortForm
end
