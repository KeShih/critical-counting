import CritFPTAS.CA1V2_P7K_S1_1dG9_Rows
import CritFPTAS.CA1V2_P7K_S1_1c

/-!
# CA-1 v2, P7K, Step 1, piece 1d, (G9) branch: the landed arrow

For `P7K.Piece1dG9` (CA1V2_P7K_S1_1d.lean:272; shortening.md:32–34, cover.md:62). From the
hypotheses of the (G9) branch, `g9_data` extracts on the concrete definitions:

* the issuing row `q` is a named row (its part is an `O`/`P` word, `tkind ≠ D`), so it emits
  `(v_o, role bit)`, `v_o` its pivot;
* the receiving row `q'` of part `j` whose `D4.rowFaces` produced the face `f`: a short terminal row
  inside a free word `u` with `u.e + g < x.t`, with the shape of `D4.outputs` (`ShortSpec`);
* every row of part `j` lies in its pad, hence off the issuer's position;
* a mark of the issuing part between the two positions when the issuer is ahead;
* `f.path` is a prefix (of length `≥ 2`) of the heat-bath leg of `q'`, or of its remote test leg,
  and the decoded last vertex `w_s` of `f.path` satisfies `dist(w_s, v_o) ≤ m + D_c` with
  `m = |mainLeg q| − 1` (the tag of `q` lies in the face; cover.md:19–32).

Reused: the unpacking of `P7K.piece1c_proof` (`C1c.row_land`, `C1c.term_row`, `C1c.back_rows`,
`C1c.atSlot_demand`, `C1c.decl_cases`, `S3w.{residual_ctx, residual_blocks, arrows_cases,
landInc, decl_facts, part_info, face_of_find, frame_shape, back_facts, restrict_terminal}`),
`D1.arrow_geom`, `D1.atSlot_legs`, `P7.altAgy.{declBalls_edist_le, slotRoot_adj}`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1.G9
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## 1. Graph distance along an arm -/

section Dist
variable (x : Instc d)

theorem chain_edist_le : ∀ {l : List x.V} {a b : x.V}, l.IsChain x.P.GS.Adj →
    l.head? = some a → l.getLast? = some b → x.P.GS.edist a b ≤ ((l.length - 1 : ℕ) : ℕ∞)
  | [], _, _, _, ha, _ => by simp at ha
  | [c], a, b, _, ha, hb => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    simp only [List.getLast?_singleton, Option.some.injEq] at hb
    subst ha; subst hb
    simp
  | c :: c' :: rest, a, b, hch, ha, hb => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    have hadj : x.P.GS.Adj c c' := (List.isChain_cons_cons.mp hch).1
    have hch' := (List.isChain_cons_cons.mp hch).2
    have hb' : (c' :: rest).getLast? = some b := by
      rw [List.getLast?_cons_cons] at hb; exact hb
    have ih := chain_edist_le hch' rfl hb'
    have h1 : x.P.GS.edist c c' ≤ 1 := by
      simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    calc x.P.GS.edist c b ≤ x.P.GS.edist c c' + x.P.GS.edist c' b := SimpleGraph.edist_triangle
      _ ≤ 1 + (((c' :: rest).length - 1 : ℕ) : ℕ∞) := add_le_add h1 ih
      _ = (((c :: c' :: rest).length - 1 : ℕ) : ℕ∞) := by
        simp only [List.length_cons]; push_cast; ring

theorem routes_chain : ∀ (pin : Bool) (n : ℕ) (pre : List x.V) (z : x.V),
    (pre ++ [z]).IsChain x.P.GS.Adj →
    ∀ path ∈ D4.routes x pin n pre z, path.IsChain x.P.GS.Adj
  | _, 0, pre, z, hc, path, hp => by
    simp only [D4.routes, List.mem_singleton] at hp; exact hp ▸ hc
  | pin, n + 1, pre, z, hc, path, hp => by
    simp only [D4.routes, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hc
    · obtain ⟨y, hy, hp⟩ := List.mem_flatMap.mp hp
      have hadj : x.P.GS.Adj z y :=
        (SimpleGraph.mem_neighborFinset x.P.GS z y).mp (Finset.mem_toList.mp hy)
      have hc' : (pre ++ [z] ++ [y]).IsChain x.P.GS.Adj := by
        refine List.isChain_append.mpr ⟨hc, List.isChain_singleton _, ?_⟩
        intro a ha b hb
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.mem_def, Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hadj
      split at hp
      · split at hp
        · rcases List.mem_singleton.mp hp with rfl; exact hc'
        · simp at hp
      · exact routes_chain pin n (pre ++ [z]) y hc' path hp

/-- The graph distance from the pivot to the end of an arm is at most its length. -/
theorem arm_edist (w : Word d x.t) (hw : x.P.live w) {i : ℕ} (hi : i ≤ x.t) {s : Fin d}
    {pin : Bool} {path : List x.V} (hp : path ∈ D4.arms x w i s pin) :
    x.P.GS.edist (D6.vertex x w i) (path.getLast?.getD x.P.root) ≤ ((path.length - 1 : ℕ) : ℕ∞) := by
  unfold D4.arms at hp
  cases hr : D4.slotRoot x w i s with
  | none => rw [hr] at hp; simp at hp
  | some y =>
    rw [hr] at hp
    have hadj : x.P.GS.Adj (D6.vertex x w i) y := P7.altAgy.slotRoot_adj x w hw hi hr
    have hch0 : ([SCB25.bareVtx x.P w i] ++ [y]).IsChain x.P.GS.Adj := by
      simp only [List.singleton_append]
      exact List.isChain_pair.mpr hadj
    have hch := routes_chain x pin _ _ y hch0 path hp
    obtain ⟨rest, hrest⟩ := D1.routes_start x pin _ [SCB25.bareVtx x.P w i] y path hp
    have hne : path ≠ [] := by rw [← hrest]; simp
    refine chain_edist_le x hch ?_ ?_
    · rw [← hrest]; rfl
    · rw [List.getLast?_eq_some_getLast hne]; rfl

end Dist

/-! ## 2. The frame of a terminal row -/

section Frame
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- A non-stop row of a residual frame lies in a free word `u` with `u.e + g < x.t`; it is an
entry of `D4.atSlot`; it is named when the terminal is ordinary (`tkind ≠ D`). -/
theorem back_info {r : Replay d x.t} {b : D4.Block d} (hb : S3w.BlockOK L.block.g x.t b)
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w (D4.restrictTo L.block.g p.R r b))
    {q0 : D4.Inc d} (hq0 : q0 ∈ D4.rows F.recd) (hst : q0.1.ch ≠ .stop) :
    (∃ u : WWord d, u.s ≤ q0.1.pos ∧ q0.1.pos ≤ u.e ∧ u.e + L.block.g < x.t ∧
      F.recd.base.term = u.toRec) ∧
    (F.recd.base.tkind ≠ .D → q0.2.nm.isSome = true) ∧
    (∃ wd name s', q0 ∈ D4.atSlot L x w wd q0.1.pos name s' ∧
      (name.isSome → ∃ (hi : q0.1.pos < x.t) (l : Fin (d - 1)),
        s' = D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨q0.1.pos, hi⟩)) l)) := by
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
    obtain ⟨-, -, wd0, name0, s0, hat0, hside0⟩ := C1c.back_rows hback ht' hu hqb
    refine ⟨⟨u, hpos_u.1, hpos_u.2, hb.termT u ht, hterm_rec⟩, ?_, ⟨wd0, name0, s0, hat0, hside0⟩⟩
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
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hback
      have hqv : q0 = v := List.mem_singleton.mp hqb
      rw [hqv]
      exact hside_nm .p a v hv
    | CO a b0 =>
      rw [hust] at hback
      obtain ⟨r1, hr1, hm⟩ := List.mem_flatMap.mp hback
      obtain ⟨r2, hr2, hflt⟩ := List.mem_filterMap.mp hm
      split at hflt
      · cases hflt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqb
        rcases hqb with h1 | h1
        · rw [h1]; exact hside_nm .oA a r1 hr1
        · rw [h1]; exact hside_nm .oB b0 r2 hr2
      · cases hflt
    | U1 _ | U2 _ _ | U3 _ _ => rw [hust] at hback; simp at hback

end Frame

/-! ## 3. The face of a landed demand -/

section Face
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

theorem phase_inj {e₁ e₂ : D4.Dart x.V} (h : D4.phase e₁ = D4.phase e₂) : e₁ = e₂ := by
  unfold D4.phase at h
  have h1 : e₁.1 = e₂.1 := by have := congrArg (fun z : Key x.V => z.1) h; simpa using this
  have h2 : [ConcreteC.vEnc e₁.2] = [ConcreteC.vEnc e₂.2] := by
    have := congrArg (fun z : Key x.V => z.2) h; simpa using this
  exact Prod.ext h1 (D1.vEnc_inj (List.singleton_injective h2))

theorem incTags_edist {z₁ z₂ : x.V} {e : D4.Dart x.V}
    (h1 : e ∈ SC.Cover.incTags x.P.GS z₁) (h2 : e ∈ SC.Cover.incTags x.P.GS z₂) :
    x.P.GS.edist z₁ z₂ ≤ 1 := by
  unfold SC.Cover.incTags at h1 h2
  obtain ⟨hadj, h1z⟩ := (mem_filter.mp h1).2
  obtain ⟨-, h2z⟩ := (mem_filter.mp h2).2
  rcases h1z with rfl | rfl <;> rcases h2z with h | h
  · rw [h, SimpleGraph.edist_self]; simp
  · rw [← h]; simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
  · rw [← h]; simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
  · rw [h, SimpleGraph.edist_self]; simp

theorem edist_nat {a b : x.V} {n : ℕ} (h : x.P.GS.edist a b ≤ (n : ℕ∞)) :
    ∃ ds : ℕ, x.P.GS.edist a b = (ds : ℕ∞) ∧ ds ≤ n := by
  have hfin := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h
  refine ⟨_, (ENat.natCast_toNat hfin).symm, ?_⟩
  have hcast : (((x.P.GS.edist a b).toNat : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
    rw [ENat.natCast_toNat hfin]; exact h
  exact_mod_cast hcast

/-- **The face of a landed demand**: the receiving row is short, `f.path` is a prefix (length
`≥ 2`) of its heat-bath leg or of its remote test leg, and its decoded last vertex is within
`m + D_c` of the issuing pivot. -/
theorem face_data (hw : x.P.live w) (hDc1 : 1 ≤ L.block.Dc)
    {q q' : D4.Inc d} {s_q : Fin d} {path_q : List x.V} {a : Key x.V} {f : D4.Face x.V}
    (hq_pos : q.1.pos ≤ x.t) (hdem : D4.demand q.1 = true) (hspec_q : ShortSpec x q.1)
    (hpath_q : path_q ∈ D4.arms x w q.1.pos s_q false)
    (hlegs_q : q.1.legs = [path_q.map ConcreteC.vEnc])
    (hta : D4.tagOf x q.1 = some a)
    (hf : f ∈ D4.rowFaces L x w q') (hfa : a ∈ f.tags)
    (hspec_q' : D4.short q'.1 = true → ShortSpec x q'.1)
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
  -- the receiving row is short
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
    all_goals simp [D4.short, hch']
  have hsp' := hspec_q' hsh'
  -- the issuing leg
  have hmain_q : D4.mainLeg q.1 = path_q.map ConcreteC.vEnc := by simp [D4.mainLeg, hlegs_q]
  set z_q := path_q.getLast?.getD x.P.root
  obtain ⟨yq, rq, -, hpath_q_eq⟩ := D1.arms_start x w hpath_q
  have hne_q : path_q ≠ [] := by rw [hpath_q_eq]; simp
  have hsite_q : q.1.site = some (ConcreteC.vEnc z_q) := by
    rw [hspec_q.2.1, hmain_q, List.getLast?_map, List.getLast?_eq_some_getLast hne_q]
    simp [z_q, List.getLast?_eq_some_getLast hne_q]
  have hvdec_q : ConcreteC.vDec x.P (q.1.site.getD 0) = z_q := by
    rw [hsite_q]; simp [ConcreteC.vDec_vEnc]
  have hed_q : x.P.GS.edist z_q (D6.vertex x w q.1.pos) ≤
      (((D4.mainLeg q.1).length - 1 : ℕ) : ℕ∞) := by
    rw [SimpleGraph.edist_comm, hmain_q, List.length_map]
    exact arm_edist x w hw hq_pos hpath_q
  -- the issuing tag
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
  -- the faces of the receiving row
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
  · -- a prefix face: the tag is physical, within `D_c − 1` of the prefix end
    obtain ⟨ℓ, hℓ, hk⟩ := List.mem_flatMap.mp hpre
    obtain ⟨k, hk_rng, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hk1, hk2⟩ := List.mem_range'_1.mp hk_rng
    have hkle : k ≤ ℓ.length := by omega
    have htklen : (ℓ.take k).length = k := List.length_take_of_le hkle
    have hk2_ge : 2 ≤ k := by dsimp only at hflen2; omega
    dsimp only at hfa
    obtain ⟨u_hit, hu_ball, hu_eq⟩ := mem_image.mp hfa
    have hed_ball : x.P.GS.edist
        (((ℓ.take k).getLast?.map (ConcreteC.vDec x.P)).getD (D6.vertex x w q'.1.pos)) u_hit ≤
        ((L.block.Dc - 1 : ℕ) : ℕ∞) := P7.altAgy.declBalls_edist_le x hu_ball
    have huz : u_hit = z_q := by
      rcases ha_spec with ⟨-, ha_eq⟩ | ⟨-, e_q, ha_eq, -⟩
      · rw [ha_eq] at hu_eq; exact congrArg Prod.fst hu_eq
      · rw [ha_eq] at hu_eq; have := congrArg Prod.snd hu_eq; simp [D4.physical, D4.phase] at this
    subst huz
    have hed_tot : x.P.GS.edist
        (((ℓ.take k).getLast?.map (ConcreteC.vDec x.P)).getD (D6.vertex x w q'.1.pos))
        (D6.vertex x w q.1.pos) ≤ ((((D4.mainLeg q.1).length - 1) + L.block.Dc : ℕ) : ℕ∞) := by
      calc x.P.GS.edist _ (D6.vertex x w q.1.pos)
          ≤ x.P.GS.edist _ z_q + x.P.GS.edist z_q (D6.vertex x w q.1.pos) :=
            SimpleGraph.edist_triangle
        _ ≤ ((L.block.Dc - 1 : ℕ) : ℕ∞) + (((D4.mainLeg q.1).length - 1 : ℕ) : ℕ∞) :=
            add_le_add hed_ball hed_q
        _ ≤ ((((D4.mainLeg q.1).length - 1) + L.block.Dc : ℕ) : ℕ∞) := by
            rw [← Nat.cast_add]; exact Nat.cast_le.mpr (by omega)
    refine ⟨edist_nat hed_tot, ?_⟩
    rcases hsp'.1 with hlen1 | ⟨hmat', hlen2⟩
    · cases hls : q'.1.legs with
      | nil => simp [hls] at hlen1
      | cons l0 rest =>
        simp only [hls, List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] at hlen1
        subst hlen1
        rw [hls] at hℓ
        rcases List.mem_singleton.mp hℓ with rfl
        left
        exact ⟨k, hk2_ge, by simpa [D4.mainLeg, hls] using hkle, by simp [D4.mainLeg, hls]⟩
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
            exact ⟨k, hk2_ge, by simpa [D4.mainLeg, hls] using hkle, by simp [D4.mainLeg, hls]⟩
          · rcases List.mem_singleton.mp hℓ1 with rfl
            right
            exact ⟨hmat', by simp [hls], k, hk2_ge, by simpa [D4.testLeg, hls] using hkle,
              by simp [D4.testLeg, hls]⟩
  · -- the output face `{a'}` on the heat-bath leg
    obtain ⟨a', ha'_eq, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hout)
    have hhead_main : q'.1.legs.head?.getD [ConcreteC.vEnc (D6.vertex x w q'.1.pos)] =
        D4.mainLeg q'.1 := by
      have hne : q'.1.legs ≠ [] := by
        rcases hsp'.1 with h1 | ⟨-, h2⟩ <;> intro h0 <;> simp [h0] at *
      cases hl : q'.1.legs with
      | nil => exact absurd hl hne
      | cons l0 rest => simp [D4.mainLeg, hl]
    have haa' : a = a' := mem_singleton.mp hfa
    subst haa'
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
      · cases hch' : q'.1.ch
        · simp [D4.short, hch'] at hsh'
        · simp [D4.short, hch'] at hsh'
        · simp only [hch', D4.tagOf] at ha'_eq
          obtain ⟨c0, hc0, ha_c0⟩ := Option.map_eq_some_iff.mp ha'_eq
          have hv : ConcreteC.vDec x.P c0 = z_q := by
            have := congrArg Prod.fst (ha_c0.trans ha_eq); simpa [D4.physical] using this
          rw [hws_eq, hc0, Option.getD_some, hv, SimpleGraph.edist_self]
          simp
        · exfalso
          simp only [hch', D4.tagOf] at ha'_eq
          obtain ⟨c0, -, ha_c0⟩ := Option.map_eq_some_iff.mp ha'_eq
          have := congrArg Prod.snd (ha_c0.trans ha_eq); simp [D4.phase, D4.physical] at this
        · exfalso
          simp only [hch'] at ha'_eq
          obtain ⟨io, -, ha_io⟩ := Option.map_eq_some_iff.mp ha'_eq
          have := congrArg Prod.snd (ha_io.trans ha_eq); simp [D4.phase, D4.physical] at this
      · have hinc_ws : e_q ∈ SC.Cover.incTags x.P.GS ws' := by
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
        exact (incTags_edist hinc_ws hinc_q).trans (by exact_mod_cast hDc1)
    have hed_tot : x.P.GS.edist ws' (D6.vertex x w q.1.pos) ≤
        ((((D4.mainLeg q.1).length - 1) + L.block.Dc : ℕ) : ℕ∞) := by
      calc x.P.GS.edist ws' (D6.vertex x w q.1.pos)
          ≤ x.P.GS.edist ws' z_q + x.P.GS.edist z_q (D6.vertex x w q.1.pos) :=
            SimpleGraph.edist_triangle
        _ ≤ (L.block.Dc : ℕ∞) + (((D4.mainLeg q.1).length - 1 : ℕ) : ℕ∞) :=
            add_le_add hed_ws_zq hed_q
        _ = ((((D4.mainLeg q.1).length - 1) + L.block.Dc : ℕ) : ℕ∞) := by
            rw [← Nat.cast_add, Nat.add_comm]
    dsimp only
    rw [hhead_main]
    refine ⟨edist_nat hed_tot, Or.inl ⟨(D4.mainLeg q'.1).length, ?_, le_rfl,
      (List.take_length).symm⟩⟩
    rw [hhead_main] at hflen2; exact hflen2

end Face

end CritFPTAS.CA1V2J.P7K.S1.G9
end
