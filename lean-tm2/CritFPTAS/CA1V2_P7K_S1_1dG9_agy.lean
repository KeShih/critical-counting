import CritFPTAS.CA1V2_P7K_S1_1dG9_agy_Helpers

/-!
# CA-1 v2, P7K, Step 1, piece 1d, (G9) branch (`P7K.piece1dG9_proof_agy`)

Proves `P7K.Piece1dG9 hd Q ε h p x` (definition in `CA1V2_P7K_S1_1d.lean:272`, shortening.md:32–34,
cover.md:62): an arrow from a row of an ordinary (`O`/`P`) part onto an unshifted face `f` of a
free terminal `j` that passes `D4.unshifted` and fails `FGeom.FG9s` forces the receiving row `q'`
of part `j` to have vanishing class sum (`S1.Vanishes`).

Mechanism on the concrete definitions:
* The issuing row `q` is a non-stop terminal row of an `O`/`P` part, so `q.2.nm.isSome`, and it
  emits `(v_o, roleBit)` into `P7.deliveries x w c`. Since parts `i ≠ j` have disjoint pads and
  `D6.vertex x w` is injective on `0..x.t`, this label is not in `D8.exempt` for the receiving
  row `q'`.
* Since `¬ FG9s S9 K9 m_arm (f.path.length - 1)`, `f.path.length ≥ 2`, so `q'` is a short row
  (`D4.short q'.1 = true`) and `f.path` is a prefix of length `k ≥ 2` of `mainLeg q'.1` (or
  `testLeg q'.1` for a remote `.mat` row). The landing condition `a ∈ f.tags` gives graph distance
  `edist ws (v_o) ≤ m_arm + L₀.block.Dc` from the endpoint `ws` of `f.path` to `v_o`.
* Recombining the receiving row `q'` (`S1.vanishes_of_firstMark` when `q'.2.nm = none`;
  `G9agy.vanishes_of_named` via `P7.recombine_terms` when `q'.2.nm.isSome`) reduces `Vanishes` to
  `P7.atGap = 0` at every threshold mask `B` with `D8.stoppedProb ≠ 0`. Any nonzero `atGap` yields
  `P7.altAgy.ActiveRowGeom` (`activeRow_of_atGap_ne_zero`), hence `FG9s` via
  `G9agy.g9_of_stoppedProb_back` (when `o < j`) or `P7.altAgy.g9_of_stoppedProb` (when `j < o`),
  contradicting `¬ FG9s`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.CA1V2J.P7.altAgy
open S1 S1.G9agy

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {d m : ℕ}

namespace S1.G9agy

/-! ## 1. Frame terminal facts (ordinary naming and terminal bounds) -/

section FrameFacts
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- A non-stop row of a residual frame lies inside a free terminal word `u` with `u.e + g < x.t`,
`F.recd.base.term = u.toRec`, and `q0.2.nm.isSome` whenever `F.recd.base.tkind ≠ .D`. -/
theorem frame_terminal_facts {r : Replay d x.t} {b : D4.Block d} (hb : S3w.BlockOK L.block.g x.t b)
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w (D4.restrictTo L.block.g p.R r b))
    {q0 : D4.Inc d} (hq0 : q0 ∈ D4.rows F.recd) (hst : q0.1.ch ≠ .stop) :
    (∃ u : WWord d, b.terminal = .wd u ∧ u.s ≤ q0.1.pos ∧ q0.1.pos ≤ u.e ∧
      u.e + L.block.g < x.t ∧ F.recd.base.term = u.toRec) ∧
    (F.recd.base.tkind ≠ .D → q0.2.nm.isSome = true) ∧
    (D4.short q0.1 = true → ShortRowSpec x q0.1) := by
  obtain ⟨-, s, -, front, hfront, back, hback, he⟩ := S3w.frame_shape hF
  have hrows : D4.rows F.recd = front ++ back := by rw [he, S3w.rows_project]
  rw [hrows] at hq0
  have hqb : q0 ∈ back := by
    rcases List.mem_append.mp hq0 with h1 | h1
    · exact absurd (stop_of_front hfront q0 h1) hst
    · exact h1
  have hterm := S3w.restrict_terminal L.block.g p.R r b
  have hB := S3w.back_facts hback
  cases ht : b.terminal with
  | ob lo hi att =>
    exfalso
    have hk : D4.kind (D4.terminal (D4.restrictTo L.block.g p.R r b)) = .wall := by
      rw [hterm, ht]; rfl
    rw [hB.wall hk] at hqb
    cases hqb
  | wd u =>
    have hmem : Item.wd u ∈ b.work := by unfold D4.Block.work; rw [ht]; simp
    obtain ⟨-, hu⟩ := hb.words u hmem
    have ht' : D4.terminal (D4.restrictTo L.block.g p.R r b) = .wd u := by rw [hterm, ht]
    have hpos_u := hB.pos u ht' hu q0 hqb
    have hterm_rec : F.recd.base.term = u.toRec := by
      rw [he]
      change D4.termRec p.R (D4.restrictTo L.block.g p.R r b).src
        (D4.terminal (D4.restrictTo L.block.g p.R r b)) = u.toRec
      rw [ht']; rfl
    obtain ⟨-, -, wd0, name0, s0, hat0, -⟩ := C1c.back_rows hback ht' hu hqb
    refine ⟨⟨u, rfl, hpos_u.1, hpos_u.2, hb.termT u ht, hterm_rec⟩, ?_, fun hsh => atSlot_short_spec hat0 hsh⟩
    intro hneD
    have hkind : F.recd.base.tkind = kindOf u.st := by
      rw [he]
      change D4.kind (D4.terminal (D4.restrictTo L.block.g p.R r b)) = kindOf u.st
      rw [ht']; rfl
    rw [hkind] at hneD
    have hside_nm : ∀ (role : Role) (a : Side d) (v : D4.Inc d),
        v ∈ D4.sideMenu L x w (D4.restrictTo L.block.g p.R r b) u role a → v.2.nm.isSome = true := by
      intro role a v hv
      unfold D4.sideMenu at hv
      split at hv
      · obtain ⟨l, -, hl⟩ := List.mem_flatMap.mp hv
        rw [(D1.atSlot_legs hl).2.2.1]; rfl
      · simp at hv
    unfold D4.terminalRows at hback
    rw [ht'] at hback
    dsimp only at hback
    cases hust : u.st with
    | CD k => rw [hust] at hneD; exact absurd rfl hneD
    | CP a =>
      rw [hust] at hback
      obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hback
      have hqv := List.mem_singleton.mp hqb
      rw [hqv]
      exact hside_nm .p a v0 hv0
    | CO a b0 =>
      rw [hust] at hback
      obtain ⟨r1, hr1, hm⟩ := List.mem_flatMap.mp hback
      obtain ⟨r2, hr2, hflt⟩ := List.mem_filterMap.mp hm
      split at hflt
      · cases hflt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqb
        rcases hqb with h1 | h2
        · rw [h1]; exact hside_nm .oA a r1 hr1
        · rw [h2]; exact hside_nm .oB b0 r2 hr2
      · cases hflt
    | U1 _ | U2 _ _ | U3 _ _ => rw [hust] at hback; simp at hback

end FrameFacts

/-! ## 2. Distance bound and prefix extraction from a landed face `f ∈ D4.rowFaces` -/

section FaceGeom
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

private theorem phase_inj {e₁ e₂ : D4.Dart x.V} (h : D4.phase e₁ = D4.phase e₂) : e₁ = e₂ := by
  unfold D4.phase at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext h1 (D1.vEnc_inj (List.singleton_injective h2))

private theorem incTags_edist_le_one {z₁ z₂ : x.V} {e : D4.Dart x.V}
    (h1 : e ∈ SC.Cover.incTags x.P.GS z₁) (h2 : e ∈ SC.Cover.incTags x.P.GS z₂) :
    x.P.GS.edist z₁ z₂ ≤ 1 := by
  unfold SC.Cover.incTags at h1 h2
  obtain ⟨hadj, h1z⟩ := (mem_filter.mp h1).2
  obtain ⟨-, h2z⟩ := (mem_filter.mp h2).2
  rcases h1z with rfl | rfl <;> rcases h2z with h | h
  · rw [h, SimpleGraph.edist_self]; exact bot_le
  · rw [← h]; simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
  · rw [← h]; simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
  · rw [h, SimpleGraph.edist_self]; exact bot_le

/-- From a landed demand `q` hitting an unshifted face `f ∈ D4.rowFaces L x w q'` that fails
`FG9s`, extract:
1. `D4.short q'.1 = true`;
2. graph distance `edist ws (D6.vertex x w q.1.pos) ≤ ((D4.mainLeg q.1).length - 1) + L.block.Dc`
   for `ws = (f.path.getLast?.map (vDec x.P)).getD (D6.vertex x w q'.1.pos)`;
3. `f.path` is a prefix of length `k ≥ 2` of `D4.mainLeg q'.1`, or of `D4.testLeg q'.1` when
   `q'.1.ch = .mat ∧ q'.1.legs.length = 2`. -/
theorem face_dist_and_prefix (hw : x.P.live w) (hDc1 : 1 ≤ L.block.Dc)
    {q q' : D4.Inc d} {s_q : Fin d} {path_q : List x.V} {a : Key x.V} {f : D4.Face x.V}
    (hq_pos : q.1.pos ≤ x.t) (hdem : D4.demand q.1 = true) (hspec_q : ShortRowSpec x q.1)
    (hpath_q : path_q ∈ D4.arms x w q.1.pos s_q false)
    (hlegs_q : q.1.legs = [path_q.map ConcreteC.vEnc])
    (hta : D4.tagOf x q.1 = some a)
    (hf : f ∈ D4.rowFaces L x w q') (hfa : a ∈ f.tags)
    (hspec_q' : D4.short q'.1 = true → ShortRowSpec x q'.1)
    (hng9 : ¬ SC.Phi.Filter.FGeom.FG9s L.block.S9 L.block.K9
      ((D4.mainLeg q.1).length - 1) (f.path.length - 1)) :
    D4.short q'.1 = true ∧
    (∃ ds : ℕ,
      x.P.GS.edist ((f.path.getLast?.map (ConcreteC.vDec x.P)).getD (D6.vertex x w q'.1.pos))
        (D6.vertex x w q.1.pos) = (ds : ℕ∞) ∧
      ds ≤ ((D4.mainLeg q.1).length - 1) + L.block.Dc) ∧
    ((∃ k, 2 ≤ k ∧ k ≤ (D4.mainLeg q'.1).length ∧ f.path = (D4.mainLeg q'.1).take k) ∨
      (q'.1.ch = .mat ∧ q'.1.legs.length = 2 ∧
        ∃ k, 2 ≤ k ∧ k ≤ (D4.testLeg q'.1).length ∧ f.path = (D4.testLeg q'.1).take k)) := by
  have hflen2 : 2 ≤ f.path.length := by
    by_contra hlt
    apply hng9
    unfold SC.Phi.Filter.FGeom.FG9s
    omega
  -- `q'` must be short
  have hsh' : D4.short q'.1 = true := by
    cases hch' : q'.1.ch
    · exfalso
      unfold D4.rowFaces at hf
      simp only [hch'] at hf
      rcases List.mem_singleton.mp hf with rfl
      simp at hflen2
    · exfalso
      unfold D4.rowFaces at hf
      simp [hch'] at hf
    · simp [D4.short, hch']
    · simp [D4.short, hch']
    · simp [D4.short, hch']
  have hsp' := hspec_q' hsh'
  -- Distance along issuing arm `path_q` to `z_q`
  have hmain_q : D4.mainLeg q.1 = path_q.map ConcreteC.vEnc := by simp [D4.mainLeg, hlegs_q]
  set z_q := path_q.getLast?.getD x.P.root
  obtain ⟨yq, rq, -, hpath_q_eq⟩ := D1.arms_start x w hpath_q
  have hlast_q : (path_q.map ConcreteC.vEnc).getLast? = some (ConcreteC.vEnc z_q) := by
    simp only [z_q, hpath_q_eq, List.getLast?_map, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
    rfl
  have hsite_q : q.1.site = some (ConcreteC.vEnc z_q) := by
    rw [hspec_q.2.1, hmain_q, hlast_q]
  have hvdec_q : ConcreteC.vDec x.P (q.1.site.getD 0) = z_q := by
    rw [hsite_q]; simp [ConcreteC.vDec_vEnc]
  have hed_q : x.P.GS.edist z_q (D6.vertex x w q.1.pos) ≤ (((D4.mainLeg q.1).length - 1 : ℕ) : ℕ∞) := by
    rw [SimpleGraph.edist_comm, hmain_q, List.length_map]
    exact arms_edist_le x w hw hq_pos hpath_q
  -- Classify issuing tag `a`
  have hq_ch : q.1.ch = .phys ∨ q.1.ch = .aux := by simpa [D4.demand] using hdem
  have ha_spec : (q.1.ch = .phys ∧ a = D4.physical z_q) ∨
      (q.1.ch = .aux ∧ ∃ e_q, a = D4.phase e_q ∧ e_q ∈ SC.Cover.incTags x.P.GS z_q) := by
    rcases hq_ch with hph | hax
    · left
      unfold D4.tagOf at hta
      rw [hph, hsite_q] at hta
      simp only [Option.map_some, Option.some.injEq, ConcreteC.vDec_vEnc] at hta
      exact ⟨hph, hta.symm⟩
    · right
      obtain ⟨e, he, hinc⟩ := hspec_q.2.2.1 hax
      rw [hvdec_q] at hinc
      unfold D4.tagOf at hta
      rw [hax, he] at hta
      simp only [Option.map_some, Option.some.injEq] at hta
      exact ⟨hax, D4.undart x e, hta.symm, hinc⟩
  -- Unpack `f ∈ D4.rowFaces L x w q'`
  have hf' : f ∈ (q'.1.legs.flatMap fun path =>
        (List.range' 1 path.length).map fun k =>
          ⟨D4.physicalSet (SC.Cover.declBalls x.P.GS (L.block.Dc - 1)
            [((path.take k).getLast?.map (ConcreteC.vDec x.P)).getD (D6.vertex x w q'.1.pos)]),
           q'.1.pos, false, false, some q'.2.rid, path.take k⟩) ++
      ((match q'.1.ch with
        | .mat => q'.1.matIO.map fun (io : ℕ × ℕ) => D4.phase (D4.undart x io.1)
        | _ => D4.tagOf x q'.1).map fun a' =>
          (⟨{a'}, q'.1.pos, false, false, some q'.2.rid,
            q'.1.legs.head?.getD [ConcreteC.vEnc (D6.vertex x w q'.1.pos)]⟩ : D4.Face x.V)).toList := by
    unfold D4.rowFaces at hf
    cases hch' : q'.1.ch <;> simp only [D4.short, hch'] at hsh'
    all_goals first | contradiction | (simp only [hch'] at hf ⊢; exact hf)
  refine ⟨hsh', ?_⟩
  rcases List.mem_append.mp hf' with hpre | hout
  · -- Prefix ball face
    obtain ⟨ℓ, hℓ, hk⟩ := List.mem_flatMap.mp hpre
    obtain ⟨k, hk_rng, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hk1, hk2⟩ := List.mem_range'_1.mp hk_rng
    have hkle : k ≤ ℓ.length := by omega
    have htklen : (ℓ.take k).length = k := List.length_take_of_le hkle
    have hk2_ge : 2 ≤ k := by dsimp only at hflen2; omega
    -- `a ∈ physicalSet (declBalls ...)`, so `q.1.ch = .phys`
    dsimp only at hfa
    obtain ⟨u_hit, hu_ball, hu_eq⟩ := mem_image.mp hfa
    have hed_ball : x.P.GS.edist
        (((ℓ.take k).getLast?.map (ConcreteC.vDec x.P)).getD (D6.vertex x w q'.1.pos)) u_hit ≤
        ((L.block.Dc - 1 : ℕ) : ℕ∞) := declBalls_edist_le x hu_ball
    have huz : u_hit = z_q := by
      rcases ha_spec with ⟨-, ha_eq⟩ | ⟨-, e_q, ha_eq, -⟩
      · rw [ha_eq] at hu_eq; exact congrArg Prod.fst hu_eq
      · rw [ha_eq] at hu_eq; have := congrArg Prod.snd hu_eq; simp [D4.physical, D4.phase] at this
    subst huz
    have hed_tot : x.P.GS.edist
        (((ℓ.take k).getLast?.map (ConcreteC.vDec x.P)).getD (D6.vertex x w q'.1.pos))
        (D6.vertex x w q.1.pos) ≤
        ((((D4.mainLeg q.1).length - 1) + L.block.Dc : ℕ) : ℕ∞) := by
      calc x.P.GS.edist _ (D6.vertex x w q.1.pos)
          ≤ x.P.GS.edist _ z_q + x.P.GS.edist z_q (D6.vertex x w q.1.pos) := SimpleGraph.edist_triangle
        _ ≤ ((L.block.Dc - 1 : ℕ) : ℕ∞) + (((D4.mainLeg q.1).length - 1 : ℕ) : ℕ∞) :=
            add_le_add hed_ball hed_q
        _ ≤ ((((D4.mainLeg q.1).length - 1) + L.block.Dc : ℕ) : ℕ∞) := by
            rw [← Nat.cast_add]; exact Nat.cast_le.mpr (by omega)
    have hfin := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed_tot
    set ws_k := ((ℓ.take k).getLast?.map (ConcreteC.vDec x.P)).getD (D6.vertex x w q'.1.pos)
    refine ⟨⟨(x.P.GS.edist ws_k (D6.vertex x w q.1.pos)).toNat, (ENat.natCast_toNat hfin).symm, by
      have hcast : (((x.P.GS.edist ws_k (D6.vertex x w q.1.pos)).toNat : ℕ) : ℕ∞) ≤
          ((((D4.mainLeg q.1).length - 1) + L.block.Dc : ℕ) : ℕ∞) := by
        rw [ENat.natCast_toNat hfin]; exact hed_tot
      exact Nat.cast_le.mp hcast⟩, ?_⟩
    -- Identify `ℓ` as `mainLeg q'.1` or `testLeg q'.1`
    rcases hsp'.1 with hlen1 | ⟨hmat', hlen2⟩
    · cases hls : q'.1.legs with
      | nil => simp [hls] at hlen1
      | cons l0 rest =>
        simp only [hls, List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] at hlen1
        subst hlen1
        rw [hls] at hℓ
        rcases List.mem_singleton.mp hℓ with rfl
        left
        refine ⟨k, hk2_ge, by simpa [D4.mainLeg, hls] using hkle, by simp [D4.mainLeg, hls]⟩
    · cases hls : q'.1.legs with
      | nil => simp [hls] at hlen2
      | cons l0 rest =>
        cases rest with
        | nil => simp [hls] at hlen2
        | cons l1 rest2 =>
          simp only [hls, List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] at hlen2
          subst hlen2
          rw [hls] at hℓ
          rcases List.mem_cons.mp hℓ with rfl | hℓ1
          · left
            refine ⟨k, hk2_ge, by simpa [D4.mainLeg, hls] using hkle, by simp [D4.mainLeg, hls]⟩
          · rcases List.mem_singleton.mp hℓ1 with rfl
            right
            refine ⟨hmat', by simp, k, hk2_ge, by simpa [D4.testLeg, hls] using hkle,
              by simp [D4.testLeg, hls]⟩
  · -- Output face `{a'}` on `mainLeg q'.1`
    obtain ⟨a', ha'_eq, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hout)
    have hhead_main : q'.1.legs.head?.getD [ConcreteC.vEnc (D6.vertex x w q'.1.pos)] = D4.mainLeg q'.1 := by
      have hne : q'.1.legs ≠ [] := by
        rcases hsp'.1 with h1 | ⟨-, h2⟩ <;> intro h0 <;> simp [h0] at *
      cases hl : q'.1.legs with
      | nil => exact absurd hl hne
      | cons l0 rest => simp [D4.mainLeg, hl]
    have haa' : a = a' := mem_singleton.mp hfa
    subst haa'
    -- The endpoint `ws` of `mainLeg q'.1` is `vDec (q'.1.site.getD 0)`
    set ws' := (((D4.mainLeg q'.1).getLast?.map (ConcreteC.vDec x.P)).getD (D6.vertex x w q'.1.pos))
    have hws_eq : ws' = ConcreteC.vDec x.P (q'.1.site.getD 0) := by
      have hne_main : D4.mainLeg q'.1 ≠ [] := by
        intro h0; rw [hhead_main, h0] at hflen2; simp at hflen2
      rw [hsp'.2.1]
      cases hgl : (D4.mainLeg q'.1).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne_main
      | some c0 => simp [ws', hgl]
    have hed_ws_zq : x.P.GS.edist ws' z_q ≤ (L.block.Dc : ℕ∞) := by
      rcases ha_spec with ⟨-, ha_eq⟩ | ⟨-, e_q, ha_eq, hinc_q⟩
      · -- `a = (z_q, [])`, so `q'.1.ch = .phys` and `ws' = z_q`
        cases hch' : q'.1.ch
        · simp [D4.short, hch'] at hsh'
        · simp [D4.short, hch'] at hsh'
        · simp only [hch', D4.tagOf] at ha'_eq
          obtain ⟨c0, hc0, ha_c0⟩ := Option.map_eq_some_iff.mp ha'_eq
          have hv : ConcreteC.vDec x.P c0 = z_q := by
            have := congrArg Prod.fst (ha_c0.trans ha_eq); simpa [D4.physical] using this
          rw [hws_eq, hc0, Option.getD_some, hv, SimpleGraph.edist_self]
          exact bot_le
        · exfalso
          simp only [hch', D4.tagOf] at ha'_eq
          obtain ⟨c0, -, ha_c0⟩ := Option.map_eq_some_iff.mp ha'_eq
          have := congrArg Prod.snd (ha_c0.trans ha_eq); simp [D4.phase, D4.physical] at this
        · exfalso
          simp only [hch'] at ha'_eq
          obtain ⟨io, -, ha_io⟩ := Option.map_eq_some_iff.mp ha'_eq
          have := congrArg Prod.snd (ha_io.trans ha_eq); simp [D4.phase, D4.physical] at this
      · -- `a = D4.phase e_q` with `e_q ∈ incTags z_q`
        have hinc_ws : e_q ∈ SC.Cover.incTags x.P.GS ws' := by
          rw [hws_eq]
          cases hch' : q'.1.ch
          · simp [D4.short, hch'] at hsh'
          · simp [D4.short, hch'] at hsh'
          · exfalso
            simp only [hch', D4.tagOf] at ha'_eq
            obtain ⟨c0, -, ha_c0⟩ := Option.map_eq_some_iff.mp ha'_eq
            have := congrArg Prod.snd (ha_c0.trans ha_eq); simp [D4.phase, D4.physical] at this
          · obtain ⟨e', he', hinc'⟩ := hsp'.2.2.1 hch'
            simp only [hch', D4.tagOf, he', Option.map_some, Option.some.injEq] at ha'_eq
            rw [phase_inj (ha'_eq.trans ha_eq)] at hinc'
            exact hinc'
          · obtain ⟨a0, b0, hmio, hinc', -⟩ := hsp'.2.2.2 hch'
            simp only [hch', hmio, Option.map_some, Option.some.injEq] at ha'_eq
            rw [phase_inj (ha'_eq.trans ha_eq)] at hinc'
            exact hinc'
        exact (incTags_edist_le_one hinc_ws hinc_q).trans (by exact_mod_cast hDc1)
    have hed_tot : x.P.GS.edist ws' (D6.vertex x w q.1.pos) ≤
        ((((D4.mainLeg q.1).length - 1) + L.block.Dc : ℕ) : ℕ∞) := by
      calc x.P.GS.edist ws' (D6.vertex x w q.1.pos)
          ≤ x.P.GS.edist ws' z_q + x.P.GS.edist z_q (D6.vertex x w q.1.pos) := SimpleGraph.edist_triangle
        _ ≤ (L.block.Dc : ℕ∞) + (((D4.mainLeg q.1).length - 1 : ℕ) : ℕ∞) := add_le_add hed_ws_zq hed_q
        _ = ((((D4.mainLeg q.1).length - 1) + L.block.Dc : ℕ) : ℕ∞) := by
            rw [← Nat.cast_add, Nat.add_comm]
    have hfin := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed_tot
    dsimp only
    rw [hhead_main]
    refine ⟨⟨(x.P.GS.edist ws' (D6.vertex x w q.1.pos)).toNat, (ENat.natCast_toNat hfin).symm, by
      have hcast : (((x.P.GS.edist ws' (D6.vertex x w q.1.pos)).toNat : ℕ) : ℕ∞) ≤
          ((((D4.mainLeg q.1).length - 1) + L.block.Dc : ℕ) : ℕ∞) := by
        rw [ENat.natCast_toNat hfin]; exact hed_tot
      exact Nat.cast_le.mp hcast⟩, Or.inl ⟨(D4.mainLeg q'.1).length, ?_, le_rfl, (List.take_length).symm⟩⟩
    rw [hhead_main] at hflen2; exact hflen2

end FaceGeom

/-! ## 3. Contradiction from nonzero `atGap` under `¬ FG9s` -/

section KillAtGap
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

open scoped Classical in
/-- Any threshold mask `B` with `stoppedProb ≠ 0` has `P7.atGap = 0` when an unshifted face
prefix `f.path` of the receiving row `q'` is within `m_arm + Dc` of an emitted non-exempt
ordinary pivot `o_piv` and violates `FG9s`. -/
theorem atGap_zero_of_not_FG9s {w : Word d x.t} (hw : x.P.live w) (η : Ω L₀ p x)
    {q' : D4.Inc d} {s : Fin d} {idx : D6.Index d x.t}
    (hphys : D6.physical x w idx = some (q'.1.pos, s))
    (hjlt : q'.1.pos < x.t) (hspec' : ShortRowSpec x q'.1)
    {req : D8.Request x} (hpath : req.path = w) (hpos : req.inc.1.pos = q'.1.pos)
    (hidx_eq : req.idx = idx)
    (hrho_eq : req.inc.1.rho = D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η.1).status) idx)
    {D_em : D8.Labels x} {B : D8.Mask d}
    (hB : B ⊆ D8.roots L₀ x req) (hprob : D8.stoppedProb L₀ x req D_em B ≠ 0)
    {o_piv m_arm : ℕ} (ho_le : o_piv ≤ x.t) (ho_ne : o_piv ≠ q'.1.pos)
    (hreach_o : D8.possible L₀ x req →
      ∃ b : Fin 2, (D6.vertex x w o_piv, b) ∈ D_em ∧
        Nat.pair (ConcreteC.vEnc (D6.vertex x w o_piv)) b.val ∉ D8.exempt x req)
    {f_path : List ℕ}
    (hpref : (∃ k, 2 ≤ k ∧ k ≤ (D4.mainLeg q'.1).length ∧ f_path = (D4.mainLeg q'.1).take k) ∨
      (q'.1.ch = .mat ∧ q'.1.legs.length = 2 ∧
        ∃ k, 2 ≤ k ∧ k ≤ (D4.testLeg q'.1).length ∧ f_path = (D4.testLeg q'.1).take k))
    (hdist : ∃ ds : ℕ,
      x.P.GS.edist ((f_path.getLast?.map (ConcreteC.vDec x.P)).getD (D6.vertex x w q'.1.pos))
        (D6.vertex x w o_piv) = (ds : ℕ∞) ∧ ds ≤ m_arm + (L₀).block.Dc)
    (g_opt : Option ℕ)
    (hg_case : q'.1.pos < o_piv →
      s = AH.N.RD8S.slotL (letterAt w ⟨q'.1.pos, hjlt⟩) →
      ∃ g0, g_opt = some g0 ∧ g0 ≤ o_piv - q'.1.pos ∧ q'.1.pos + g0 ≤ x.t)
    (hng9 : ¬ SC.Phi.Filter.FGeom.FG9s (L₀).block.S9 (L₀).block.K9 m_arm (f_path.length - 1)) :
    P7.atGap L₀ p x w η idx (er q'.1)
      (if D8.possible L₀ x req then some (D8.stopped L₀ x req B, 1) else none) g_opt = 0 := by
  by_contra hat
  obtain ⟨hK, -, hb2, -, -, -, -, -⟩ := plan_filter_consts hd Q ε h p x
  have hdec := plan_decay_bounds hd Q ε h
  set ρ₀ := D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η.1).status) idx
  set e_B : D8.Deform d := if D8.possible L₀ x req then some (D8.stopped L₀ x req B, 1) else none
  have htree_eq : D8.tree x req = D8.slot x w idx ρ₀ := by
    unfold D8.tree; rw [hpath, hidx_eq, hrho_eq]
  have he_ok : ∀ sp v, e_B = some (sp, v) →
      v = 1 ∧ SCShort.StopRootsOK (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
        (D8.T0D (D8.slot x w idx ρ₀)) sp := by
    intro sp v he
    unfold e_B at he
    split_ifs at he with hp0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact ⟨rfl, htree_eq ▸ stopRootsOK_stopped L₀ x req B⟩
  have hmat_site : (er q'.1).ch = .mat → (er q'.1).site = (D4.mainLeg (er q'.1)).getLast? ∧
      ∃ a b, (er q'.1).matIO = some (a, b) ∧
        (D4.undart x b ∈ SC.Cover.incTags x.P.GS (ConcreteC.vDec x.P ((er q'.1).site.getD 0)) ↔
          (er q'.1).legs.length = 1) := by
    intro hmat
    obtain ⟨a, b, hmio, -, hiff⟩ := hspec'.2.2.2 hmat
    exact ⟨hspec'.2.1, a, b, hmio, hiff⟩
  have hact := activeRow_of_atGap_ne_zero hd hK hb2 hw η idx ρ₀ e_B g_opt (er q'.1)
    hspec'.1 hmat_site
    (fun j0 s0 hph => by rw [hphys] at hph; obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hph); exact hjlt.le)
    he_ok hat
  obtain ⟨j0, s0, u0, z, hag⟩ := hact
  obtain ⟨hj0, hs0⟩ := Prod.mk.inj (Option.some.inj (hag.hphys.symm.trans hphys))
  subst j0; subst s0
  -- Extract tree position `s_pos` for `f_path`
  have hpos_data : ∃ s_pos : SC.Proj.Pos (d - 1),
      s_pos ∈ SCShort.allPos (D8.layout x (D6.Grid L₀ p x) (D8.tree x req) e_B) ∧
      s_pos.length + 1 = f_path.length - 1 ∧
      CompT11.layLab (D8.tree x req).c s_pos =
        some (((f_path.getLast?.map (ConcreteC.vDec x.P)).getD (D6.vertex x w q'.1.pos))) ∧
      (∀ g0, g_opt = some g0 →
        SC.Phi.K4.k4case2 (L₀).block.Lblk (L₀).block.bblk (L₀).block.Bbuf (L₀).block.omegaK4 g0
          (D8.T0D (D8.tree x req)) (D8.tree x req).J (fun q => deformStops e_B q = true) = .c →
        ¬ (SC.Proj.k4a (L₀).block.Lblk (L₀).block.Bbuf (L₀).block.omegaK4 g0 (D8.tree x req).J <+: s_pos)) := by
    rcases hpref with ⟨k, hk2, hkle, rfl⟩ | ⟨hmat', hlen2, k, hk2, hkle, rfl⟩
    · obtain ⟨hpre, hs_all, hslen, hslab⟩ :=
        arm_pos_of_take_node (w := w) (j := q'.1.pos) hag.hz_nd hag.harm_z hk2 hkle
      refine ⟨z.take (k - 2), htree_eq.symm ▸ hs_all, hslen, htree_eq.symm ▸ hslab, ?_⟩
      intro g0 hg0 hc hka
      exact hag.hk4_not_z g0 hg0 (htree_eq ▸ hc) ((htree_eq ▸ hka).trans hpre)
    · obtain ⟨γ, -, hγ_pin, -, harm_γ, hnot_γ⟩ := hag.hremote hmat' hlen2
      have hγ_lf : γ ∈ SC.Proj.leaves (D8.layout x (D6.Grid L₀ p x) (D8.slot x w idx ρ₀) e_B) :=
        (mem_filter.mp hγ_pin).1
      obtain ⟨hpre, hs_all, hslen, hslab⟩ :=
        arm_pos_of_take_leaf (w := w) (j := q'.1.pos) hγ_lf harm_γ hk2 hkle
      refine ⟨γ.take (k - 2), htree_eq.symm ▸ hs_all, hslen, htree_eq.symm ▸ hslab, ?_⟩
      intro g0 hg0 hc hka
      exact hnot_γ g0 hg0 (htree_eq ▸ hc) ((htree_eq ▸ hka).trans hpre)
  obtain ⟨s_pos, hs_all, hslen, hslab, hnot_k4a⟩ := hpos_data
  -- Derive `FG9s` in both orderings of `o_piv` and `q'.1.pos`
  have hfg9 : SC.Phi.Filter.FGeom.FG9s (L₀).block.S9 (L₀).block.K9 m_arm (s_pos.length + 1) := by
    rcases lt_or_gt_of_ne ho_ne with ho_lt | hj_lt
    · exact g9_of_stoppedProb_back hd L₀ p x w hK hdec hw req hpath hjlt.le hpos
        (hidx_eq.symm ▸ hphys) hag.hroot (hidx_eq.symm ▸ hag.hwt) (hrho_eq.symm ▸ hag.hn)
        hB hprob ho_lt hreach_o hs_all hslab hdist
    · by_cases hsucc : s = AH.N.RD8S.slotL (letterAt w ⟨q'.1.pos, hjlt⟩)
      · obtain ⟨g0, hg0, hg0_le, hg0_t⟩ := hg_case hj_lt hsucc
        have hJ_eq : (D8.tree x req).J = fun k => D8.nextIdx (D8.tree x req).c
            (D6.vertex x w (q'.1.pos + 2 + k))
            (D8.chain (D8.tree x req).c (D6.vertex x w) q'.1.pos k) := by
          rw [htree_eq]; simp [D8.slot, hphys]
        have hsp_eq : (fun q => deformStops e_B q = true) =
            (fun q => (if D8.possible L₀ x req then D8.stopped L₀ x req B else fun _ => false) q = true) := by
          funext q; unfold deformStops e_B; split_ifs <;> rfl
        refine g9_of_stoppedProb hd L₀ p x w hK hdec hw req hpath hjlt hpos
          (hidx_eq.symm ▸ hphys) hag.hroot (hidx_eq.symm ▸ hag.hwt) (hrho_eq.symm ▸ hag.hn)
          hB hprob ho_le ho_ne hreach_o hs_all hslab g0 hg0_t (Or.inr ⟨fun _ => hg0_le, ?_, ?_⟩) hdist
        · rw [← hJ_eq, ← hsp_eq, htree_eq]
          exact hag.hk4_ne_a g0 hg0
        · rw [← hJ_eq, ← hsp_eq]
          exact hnot_k4a g0 hg0
      · exact g9_of_stoppedProb hd L₀ p x w hK hdec hw req hpath hjlt hpos
          (hidx_eq.symm ▸ hphys) hag.hroot (hidx_eq.symm ▸ hag.hwt) (hrho_eq.symm ▸ hag.hn)
          hB hprob ho_le ho_ne hreach_o hs_all hslab 0 (by omega) (Or.inl hsucc) hdist
  rw [hslen] at hfg9
  exact hng9 hfg9

end KillAtGap

end S1.G9agy

/-! ## 4. Main theorem: `P7K.piece1dG9_proof_agy` -/

section Main
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

open S1 S1.D1 S1.G9agy in
/-- **The (G9) branch of piece 1d** (`P7K.Piece1dG9`, shortening.md:32–34, cover.md:62). -/
theorem piece1dG9_proof_agy : Piece1dG9 hd Q ε h p x := by
  classical
  intro hx w c hPl i j q hq htg hch o_out k_wit n_face f hout hwit hfn hfs _hun hkd hng9
  obtain ⟨hw, r, hr, bs, hbs, hc⟩ := hPl
  have hR : 1 ≤ p.R := hx.1
  obtain ⟨-, -, -, hDc1, -, hg, -, -⟩ := plan_filter_consts hd Q ε h p x
  obtain ⟨hdec, -, -⟩ := (placedNF_iff L₀ p x w _ c).mp hc
  have hfm : f ∈ D4.terminalFaces L₀ x w (D4.placed c j) := List.mem_of_getElem? hfn
  -- Unpack `D4.decorate` and context
  obtain ⟨fs, wired, hF, hW, -, hceq⟩ := mem_decorate.mp hdec
  subst hceq
  let c := wired.map (D4.emit L₀ x w (D4.matrix wired))
  have hfs_prod : fs ∈ D4.product ((bs.map (D4.restrictTo (L₀).block.g p.R r)).map
      (D4.frames L₀ p x w)) :=
    mem_product.mpr (List.forall₂_map_left_iff.mpr hF)
  have hctx := S3w.residual_ctx hd hR hg hr hbs hfs_prod
  obtain ⟨hblk, -⟩ := S3w.residual_blocks hd hR hg hr hbs
  have hW' : List.Forall₂ (fun F W => W ∈ D4.wire x w (S3w.dsOf L₀ x w fs) (S3w.rsOf fs) F)
      fs wired := hW
  have hik : i.val < fs.length := by have := i.isLt; have := hW.length_eq; simp at *; omega
  have hjk : j.val < fs.length := by have := j.isLt; have := hW.length_eq; simp at *; omega
  have hlenF : (bs.map (D4.restrictTo (L₀).block.g p.R r)).length = fs.length := hF.length_eq
  have hi_bs : i.val < bs.length := by simp at hlenF; omega
  have hj_bs : j.val < bs.length := by simp at hlenF; omega
  set Fi := fs.get ⟨i.val, hik⟩
  set Fj := fs.get ⟨j.val, hjk⟩
  have hFi_m : Fi ∈ fs := List.get_mem _ _
  have hFj_m : Fj ∈ fs := List.get_mem _ _
  have hFi_fr : Fi ∈ D4.frames L₀ p x w (D4.restrictTo (L₀).block.g p.R r (bs[i.val]'hi_bs)) := by
    have h1 := hF.get (by simpa using hi_bs) hik
    simp only [List.get_eq_getElem, List.getElem_map] at h1; exact h1
  have hFj_fr : Fj ∈ D4.frames L₀ p x w (D4.restrictTo (L₀).block.g p.R r (bs[j.val]'hj_bs)) := by
    have h1 := hF.get (by simpa using hj_bs) hjk
    simp only [List.get_eq_getElem, List.getElem_map] at h1; exact h1
  have hbi : bs[i.val]'hi_bs ∈ bs := List.getElem_mem _
  have hbj : bs[j.val]'hj_bs ∈ bs := List.getElem_mem _
  -- Issuing row `q0` behind `q` and its landing on face `f`
  obtain ⟨q0, hq0, harr⟩ := C1c.row_land hW' (D4.matrix wired) i hik hq
  have hsame := S3w.arrows_same harr
  have hland : D4.demand q0.1 = true ∧ ∃ a D f_l n_l, D4.tagOf x q0.1 = some a ∧
      D ∈ S3w.dsOf L₀ x w fs ∧ (q0.2.wd ≠ D.owner ∨ D.str = true) ∧
      D.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) = some (f_l, n_l) ∧
      q = S3w.landInc x w q0 a D f_l n_l := by
    rcases S3w.arrows_cases harr with ⟨hmat, _, _, _, _, _, _, _, _, hqq⟩ | hland | ⟨_, _, hqq⟩
    · exfalso; rw [hqq] at hch; exact hch hmat
    · exact hland
    · exfalso; rw [hqq, ((hctx.gen Fi hFi_m).row q0 hq0).tgt] at htg; cases htg
  obtain ⟨hdem0, a_tag, D_dec, f_l, n_l, hta0, hD_mem, hguard, hfind, hq_eq⟩ := hland
  have hwl_D : D_dec.wall = false := by
    cases hwD : D_dec.wall
    · rfl
    · rw [hq_eq] at hout; simp [S3w.landInc, hwD] at hout
  have hstr_D : D_dec.str = false := by
    cases hsD : D_dec.str
    · rfl
    · rw [hq_eq] at hout; simp [S3w.landInc, hwl_D, hsD] at hout
  have hown_ne : q0.2.wd ≠ D_dec.owner := by
    rcases hguard with h1 | h1
    · exact h1
    · rw [hstr_D] at h1; cases h1
  obtain ⟨F', hF'm, hDF'⟩ := List.mem_flatMap.mp hD_mem
  have hok' := S3w.decl_facts (hctx.gen F' hF'm) hDF'
  have hpj := (S3w.part_info hctx hW' (D4.matrix wired) j).same
  have hpi := (S3w.part_info hctx hW' (D4.matrix wired) i).same
  have hF'j : F' = Fj := by
    apply hctx.tmarkInj hF'm hFj_m
    have h1 : some D_dec.owner = some (D4.placed c j).base.tmark := by
      rw [hq_eq] at htg; exact htg
    rw [← hok'.owner, Option.some.inj h1, hpj.tmark]
  subst hF'j
  have hfaces_D : D_dec.faces = D4.terminalFaces L₀ x w (D4.placed c j) := by
    rcases C1c.decl_cases hDF' with ⟨hs', -⟩ | ⟨-, lo, hi, att, ht, -⟩ | ⟨-, -, -, hfaces⟩
    · rw [hstr_D] at hs'; cases hs'
    · exfalso
      have hk' : Fj.recd.base.tkind = .wall := by rw [(hctx.gen Fj hFj_m).kind, ht]; rfl
      rw [hok'.wall, hk'] at hwl_D; simp at hwl_D
    · rw [hfaces, hpj.terminalFaces]
  have hnl_eq : n_l = n_face := by
    rw [hq_eq] at hwit
    simp only [S3w.landInc, Option.some.injEq] at hwit
    exact (Nat.pair_eq_pair.mp hwit).2
  have hfl_eq : f_l = f := by
    have h1 : D_dec.faces[n_l]? = some f_l :=
      List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hfind)
    rw [hfaces_D, hnl_eq, hfn] at h1
    exact (Option.some.inj h1).symm
  have hfa : a_tag ∈ f.tags := by
    have h1 := List.find?_some hfind
    rw [hfl_eq] at h1
    simpa using h1
  -- Issuing row `q` facts: non-stop, ordinary (`q.2.nm = some nm_q`), short spec, arm
  have hst0 : q0.1.ch ≠ .stop := by
    intro h0; simp [D4.demand, h0] at hdem0
  have hsh0 : D4.short q0.1 = true := by
    have : q0.1.ch = .phys ∨ q0.1.ch = .aux := by simpa [D4.demand] using hdem0
    rcases this with h1 | h1 <;> simp [D4.short, h1]
  obtain ⟨⟨ui, -, -, hq0_le_u, hui_t, -⟩, hnm_of_neD, hspec0_fn⟩ :=
    frame_terminal_facts (hblk _ hbi) hFi_fr hq0 hst0
  have hFi_neD : Fi.recd.base.tkind ≠ .D := by rw [← hpi.tkind]; exact hkd
  have hq0_nm_some : q0.2.nm.isSome = true := hnm_of_neD hFi_neD
  obtain ⟨nm_q, hnm_q⟩ : ∃ nm_q, q.2.nm = some nm_q := by
    rw [S3w.Same.nm hsame]
    exact Option.isSome_iff_exists.mp hq0_nm_some
  have hspec_q : ShortRowSpec x q.1 := ShortRowSpec.of_same hsame (hspec0_fn hsh0)
  have hdem_q : D4.demand q.1 = true := by
    unfold D4.demand; rw [S3w.Same.ch hsame]; exact hdem0
  have hta_q : D4.tagOf x q.1 = some a_tag := by
    unfold D4.tagOf; rw [S3w.Same.ch hsame, S3w.Same.site hsame, S3w.Same.phase hsame]; exact hta0
  -- Geometry from `D1.arrow_geom`: `q'`, `RowShape`, `Sep`
  obtain ⟨-, hshq, q', hq', hfq', hshq', hsep⟩ :=
    D1.arrow_geom hd hR hg hr hbs hdec i j hq htg hout hfm hfs
  obtain ⟨kq', hkq'⟩ := List.mem_iff_getElem?.mp hq'
  have hPj : c[j.val]? = some (c.get j) := by simp
  -- Arm of `q`
  obtain ⟨hq_pos, s_q, -, -, hlegs_q_cases⟩ := hshq
  obtain ⟨path_q, hpath_q, hlegs_q⟩ : ∃ path ∈ D4.arms x w q.1.pos s_q false,
      q.1.legs = [path.map ConcreteC.vEnc] := by
    rcases hlegs_q_cases with ⟨hf0, -⟩ | ⟨path, hp, hk⟩
    · simp [D4.demand, hf0] at hdem_q
    · rcases hk with ⟨-, hl⟩ | ⟨hm, -⟩
      · exact ⟨path, hp, hl⟩
      · simp [D4.demand, hm] at hdem_q
  -- Receiving frame row `q0'` behind `q'`
  obtain ⟨q0', hq0', harr'⟩ := C1c.row_land hW' (D4.matrix wired) j hjk hq'
  have hsame' := S3w.arrows_same harr'
  have hst0' : q0'.1.ch ≠ .stop := by
    intro h0
    rw [D1.rowFaces_same hsame'] at hfq'
    unfold D4.rowFaces at hfq'
    simp [h0] at hfq'
  obtain ⟨⟨uj, -, huj_le, hq0'_le_u, huj_t, hFj_term⟩, -, hspec0'_fn⟩ :=
    frame_terminal_facts (hblk _ hbj) hFj_fr hq0' hst0'
  have hspec_q'_fn : D4.short q'.1 = true → ShortRowSpec x q'.1 := fun hsh' =>
    ShortRowSpec.of_same hsame' (hspec0'_fn (by unfold D4.short at hsh' ⊢; rw [← S3w.Same.ch hsame']; exact hsh'))
  -- Distance bound and leg prefix from `face_dist_and_prefix`
  obtain ⟨hsh', hdist, hpref⟩ := face_dist_and_prefix hw hDc1 hq_pos hdem_q hspec_q hpath_q hlegs_q
    hta_q hfq' hfa hspec_q'_fn hng9
  have hspec_q' := hspec_q'_fn hsh'
  -- Terminal bounds for `q'` and `(c.get j).recd.base.term`
  have hterm_j : (D4.placed c j).base.term = uj.toRec := by
    have hj_w : j.val < wired.length := by have := j.isLt; simp at this; exact this
    have hGj := hW'.get hjk hj_w
    obtain ⟨qs, -, hWeq⟩ := S3w.wire_rows hGj
    have hP : D4.placed c j = D4.signed (D4.matrix wired) (D4.project Fj.recd.base qs) := by
      change ((wired.map (D4.emit L₀ x w (D4.matrix wired)))[j.val]'j.isLt).recd = _
      rw [List.getElem_map]
      change (D4.signed _ (wired[j.val]'hj_w).recd) = _
      have : wired[j.val]'hj_w = { Fj with recd := D4.project Fj.recd.base qs } := hWeq
      rw [this]
    rw [hP]
    exact hFj_term
  have hq'_s : (D4.placed c j).base.term.s ≤ q'.1.pos := by
    rw [hterm_j, S3w.Same.pos hsame']; exact huj_le
  have hq'_e : q'.1.pos ≤ (D4.placed c j).base.term.e := by
    rw [hterm_j, S3w.Same.pos hsame']; exact hq0'_le_u
  have he_lt : (D4.placed c j).base.term.e < x.t := by
    rw [hterm_j]; omega
  have hjlt : q'.1.pos < x.t := by omega
  -- `i ≠ j` and distinctness of `q.1.pos` from every row position of part `j`
  have hij : i ≠ j := by
    intro heq; subst heq
    have hwd0 : q0.2.wd = Fi.recd.base.tmark := (hctx.gen Fi hFi_m).termWd q0 hq0 hst0
    exact hown_ne (hwd0.trans hok'.owner.symm)
  have hij_fs : (⟨i.val, hik⟩ : Fin fs.length) ≠ ⟨j.val, hjk⟩ :=
    fun h1 => hij (Fin.ext (by simpa using congrArg Fin.val h1))
  have hdisj := hctx.disj ⟨i.val, hik⟩ ⟨j.val, hjk⟩ hij_fs
  have hpos_q0 := (hctx.pos Fi hFi_m).pos q0 hq0
  have hne_row_j : ∀ y ∈ D4.rows (D4.placed c j), y.1.pos ≤ x.t ∧ y.1.pos ≠ q.1.pos := by
    intro y hy
    obtain ⟨y0, hy0, har_y⟩ := C1c.row_land hW' (D4.matrix wired) j hjk hy
    have hpy := (hctx.pos Fj hFj_m).pos y0 hy0
    have hlast_j := (hctx.pos Fj hFj_m).lastT
    have hypos : y.1.pos = y0.1.pos := S3w.Same.pos (S3w.arrows_same har_y)
    have hqpos_eq : q.1.pos = q0.1.pos := S3w.Same.pos hsame
    refine ⟨by omega, fun heq => ?_⟩
    rw [hypos, hqpos_eq] at heq
    exact D1.not_eq_of_pads (by change 1 ≤ (L₀).block.g; omega) hdisj hpos_q0 (heq ▸ hpy)
  have ho_ne : q.1.pos ≠ q'.1.pos := (hne_row_j q' hq').2.symm
  -- Non-exempt delivery from `q`
  set b_role : Fin 2 := ⟨if nm_q.role = .oB then 1 else 0, by split_ifs <;> omega⟩
  have hdeliv : (D6.vertex x w q.1.pos, b_role) ∈ P7.deliveries x w c :=
    (mem_deliveries_of_nm i hq hnm_q).1
  have hreach_o : ∀ req : D8.Request x, req.path = w → req.recd = (c.get j).recd →
      D8.possible L₀ x req →
      ∃ b : Fin 2, (D6.vertex x w q.1.pos, b) ∈ P7.deliveries x w c ∧
        Nat.pair (ConcreteC.vEnc (D6.vertex x w q.1.pos)) b.val ∉ D8.exempt x req := by
    intro req hpath_req hrecd_req _
    refine ⟨b_role, hdeliv, not_mem_exempt_of_ne_pos hw hpath_req hq_pos b_role ?_⟩
    rw [hrecd_req]; exact hne_row_j
  -- Mark between `q'` and `q` when `q'.1.pos < q.1.pos`
  have hmark_fwd : q'.1.pos < q.1.pos →
      ∃ mk ∈ marksOf x w c, q'.1.pos < mk ∧ mk ≤ q.1.pos ∧ mk ≤ x.t := by
    intro hlt
    rcases hsep with ⟨h1, -⟩ | ⟨-, mk, hmk, hm1, hm2, hm3⟩
    · omega
    · exact ⟨mk, hmk, hm1, hm2, hm3⟩
  -- Prove `Vanishes L₀ p x w c j.val kq'` by splitting on `q'.2.nm`
  refine ⟨j.val, kq', ?_⟩
  cases hnm' : q'.2.nm with
  | none =>
    refine vanishes_of_firstMark hd hPj hkq' hsh' hnm' ?_
    intro s hs η idx hidx
    obtain ⟨hphys', -⟩ := physical_index (w := w) hnm' hs hidx
    set req := P7.dirReq L₀ p x w η (c.get j).recd idx q'.2.wd (er q'.1)
    have hkill : ∀ g_opt : Option ℕ,
        (q'.1.pos < q.1.pos → s = AH.N.RD8S.slotL (letterAt w ⟨q'.1.pos, hjlt⟩) →
          ∃ g0, g_opt = some g0 ∧ g0 ≤ q.1.pos - q'.1.pos ∧ q'.1.pos + g0 ≤ x.t) →
        P7.gapProbe L₀ p x w η (c.get j).recd idx q'.2.wd (er q'.1) (P7.deliveries x w c) 1 g_opt = 0 := by
      intro g_opt hg_case
      unfold P7.gapProbe
      refine Finset.sum_eq_zero fun B hB => ?_
      by_cases hprob : D8.stoppedProb L₀ x req (P7.deliveries x w c) B = 0
      · change (D8.stoppedProb L₀ x req (P7.deliveries x w c) B : ℂ) * _ = 0
        rw [hprob]; simp
      · have hat := atGap_zero_of_not_FG9s hd Q ε h p x hw η hphys' hjlt hspec_q'
          (req := req) rfl rfl rfl rfl (mem_powerset.mp hB) hprob hq_pos ho_ne
          (hreach_o req rfl rfl) hpref hdist g_opt hg_case hng9
        rw [hat, mul_zero]
    by_cases hsuc : D8.successor x w (er q'.1) = true
    · rw [if_pos hsuc]
      unfold SC.KID.kAtFirstMark
      have hpos_er : (er q'.1).pos = q'.1.pos := rfl
      rw [hpos_er]
      split_ifs with hfg
      · refine hkill (some (SC.KID.firstGap q'.1.pos (x.t - q'.1.pos) (marksOf x w c))) ?_
        intro hlt _
        obtain ⟨mk, hmk, hm1, hm2, hm3⟩ := hmark_fwd hlt
        have hgle := D1.firstGap_le (pos := q'.1.pos) (n := x.t - q'.1.pos) (g := mk - q'.1.pos)
          (M := marksOf x w c) (by omega) (by omega)
          (by rw [show q'.1.pos + (mk - q'.1.pos) = mk by omega]; exact hmk)
        exact ⟨_, rfl, by omega, by omega⟩
      · refine hkill none ?_
        intro hlt _
        exfalso
        obtain ⟨mk, hmk, hm1, hm2, hm3⟩ := hmark_fwd hlt
        have hgle := D1.firstGap_le (pos := q'.1.pos) (n := x.t - q'.1.pos) (g := mk - q'.1.pos)
          (M := marksOf x w c) (by omega) (by omega)
          (by rw [show q'.1.pos + (mk - q'.1.pos) = mk by omega]; exact hmk)
        change ¬ SC.KID.firstGap q'.1.pos (x.t - q'.1.pos) (marksOf x w c) ≤ x.t - q'.1.pos at hfg
        omega
    · rw [if_neg hsuc]
      refine hkill none ?_
      intro _ hss
      exfalso
      apply hsuc
      have h1 : AH.slotChron w q'.1.pos = some (AH.N.RD8S.slotL (letterAt w ⟨q'.1.pos, hjlt⟩)) := by
        unfold AH.slotChron; rw [dif_pos hjlt]; rfl
      show decide ((AH.slotChron w q'.1.pos).map Fin.val = q'.1.slot) = true
      rw [h1, hs, hss]; simp
  | some nm' =>
    obtain ⟨-, s_sh, hsl_sh, hside_sh, hlegs_sh⟩ := hshq'
    have hside_nm : ∃ (hi : q'.1.pos < x.t) (l : Fin (d - 1)),
        s_sh = D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨q'.1.pos, hi⟩)) l :=
      hside_sh (by rw [hnm']; rfl)
    have hroot_sh : ∃ u, D4.slotRoot x w q'.1.pos s_sh = some u := by
      rcases hlegs_sh with ⟨hf0, -⟩ | ⟨path', hp', -⟩
      · simp [D4.short, hf0] at hsh'
      · obtain ⟨u, -, hu, -⟩ := D1.arms_start x w hp'
        exact ⟨u, hu⟩
    obtain ⟨u_sh, hu_sh⟩ := hroot_sh
    refine vanishes_of_named hd hPj hkq' hsh' hnm' ?_ ?_
    · intro s hs idx hidx
      have hss : s = s_sh := Fin.ext (Option.some.inj (hs.symm.trans hsl_sh))
      subst hss
      exact physical_index_named hw hnm' hs hidx hq'_s hq'_e he_lt hu_sh hside_nm
    · intro s hs η idx hidx
      dsimp only
      intro B hB hprob
      have hss : s = s_sh := Fin.ext (Option.some.inj (hs.symm.trans hsl_sh))
      subst hss
      have hphys' := physical_index_named hw hnm' hs hidx hq'_s hq'_e he_lt hu_sh hside_nm
      set ρ₀ := D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η.1).status) idx
      set z_row := { er q'.1 with traj := legsEdgeCount (er q'.1), term := .z4, rho := ρ₀ }
      set req : D8.Request x := ⟨w, (c.get j).recd, swapInc q' z_row, idx⟩
      refine atGap_zero_of_not_FG9s hd Q ε h p x hw η hphys' hjlt hspec_q'
        (req := req) rfl rfl rfl rfl (mem_powerset.mp hB) hprob hq_pos ho_ne
        (hreach_o req rfl rfl) hpref hdist none ?_ hng9
      intro _ hsucc_eq
      obtain ⟨hi_nm, l, hl_eq⟩ := hside_nm
      exact absurd (hl_eq.symm.trans hsucc_eq) (C1c.sideSlot_ne _ _)

end Main

end CritFPTAS.CA1V2J.P7K
end
