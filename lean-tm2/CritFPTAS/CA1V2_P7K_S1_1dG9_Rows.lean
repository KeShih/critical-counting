import CritFPTAS.CA1V2_P7K_S1_1dG9_Back
import CritFPTAS.CA1V2_P7K_S1_1d

/-!
# CA-1 v2, P7K, Step 1, piece 1d, (G9) branch: rows, named classes, prefixes, deliveries

Helpers for `P7K.piece1dG9_proof` (CA1V2_P7K_S1_1dG9.lean; shortening.md:32–34):

* `ShortSpec`: the structural fields of a short label of `D4.outputs` (legs, heat-bath site,
  phase and matrix darts), kept by `S3w.Same` and `er`.
* `physical_named`: the physical label of a named (O/P side) terminal row is its own position and
  slot (the side is real: `D6.realSide`).
* `vanishes_named`: for a named short row the class of `S1.Vanishes` is the multiplier times the
  shortened probe `P7.lawProbe` (`P7.recombine_terms`), so it vanishes once every stop mask of
  positive law gives `P7.atGap … none = 0`.
* `prefix_node`, `prefix_leaf`: a prefix `leg.take k` of the arm of a position of the layout is the
  arm of the prefix position, with the decoded last vertex as label.
* `mem_deliveries`, `not_exempt`: a named row of the placement delivers `(v_o, role bit)`; the label
  is not exempt for a row of another part.

Reused: `S1.{mem_atSlot, mem_alternatives, er_fields, er_of_mem_terms, er_of_mem, index_swapInc,
multiplier_swapInc, winOK_iff_marksOf}`, `S1.D1.{arms_start, armOf_some, undart_dart, vEnc_inj,
slotRoot_ne_pred}`, `S1.C1c.{slot_of_root, sideSlot_ne}`, `S3w.{Same.*, terms_form}`,
`P7.recombine_terms`, `P7.altAgy.{nodes_of_prefix, leaf_parent_mem_nodes}`,
`SCB25.bare_path_props`, `SC.KID.{bare_path_simple, forbWinAlt_eq}`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1.G9
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## 1. The structure of a short label -/

section Spec
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

/-- The structural fields of a short label (`ch ∈ {phys, aux, mat}`) of `D4.outputs`. -/
def ShortSpec (x : Instc d) (r : RowD) : Prop :=
  (r.legs.length = 1 ∨ (r.ch = .mat ∧ r.legs.length = 2)) ∧
  r.site = (D4.mainLeg r).getLast? ∧
  (r.ch = .aux → ∃ e, r.phase = some e ∧
    D4.undart x e ∈ SC.Cover.incTags x.P.GS (ConcreteC.vDec x.P (r.site.getD 0))) ∧
  (r.ch = .mat → ∃ a b, r.matIO = some (a, b) ∧
    D4.undart x a ∈ SC.Cover.incTags x.P.GS (ConcreteC.vDec x.P (r.site.getD 0)) ∧
    (D4.undart x b ∈ SC.Cover.incTags x.P.GS (ConcreteC.vDec x.P (r.site.getD 0)) ↔
      r.legs.length = 1))

theorem ShortSpec.of_same {q0 q : D4.Inc d} (h : S3w.Same q0 q)
    (hs : ShortSpec x q0.1) : ShortSpec x q.1 := by
  unfold ShortSpec at hs ⊢
  rw [D4.mainLeg, S3w.Same.legs h, S3w.Same.ch h, S3w.Same.site h, S3w.Same.phase h,
    S3w.Same.matIO h]
  exact hs

theorem outputs_spec {i : ℕ} {s : Fin d} {r : RowD} (h : r ∈ D4.outputs x w i s) :
    ShortSpec x r := by
  obtain ⟨path, hp, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨y, rest, -, rfl⟩ := D1.arms_start x w hp
  set z := (SCB25.bareVtx x.P w i :: y :: rest).getLast?.getD x.P.root
  have hlast : ((SCB25.bareVtx x.P w i :: y :: rest).map ConcreteC.vEnc).getLast? =
      some (ConcreteC.vEnc z) := by
    simp only [z, List.getLast?_map, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
    rfl
  have hvdec : ConcreteC.vDec x.P ((some (ConcreteC.vEnc z)).getD 0) = z := by
    simp [ConcreteC.vDec_vEnc]
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨Or.inl rfl, hlast.symm, fun hc => by simp [D4.vacant] at hc,
      fun hc => by simp [D4.vacant] at hc⟩
  obtain ⟨q0, hq0, hu⟩ := List.mem_flatMap.mp ha
  have hq0_inc : q0 ∈ SC.Cover.incTags x.P.GS z := mem_toList.mp hq0
  rcases List.mem_cons.mp hu with rfl | hu
  · refine ⟨Or.inl rfl, hlast.symm, fun _ => ⟨D4.dart q0, rfl, ?_⟩, fun hc => by simp at hc⟩
    rw [D1.undart_dart, hvdec]; exact hq0_inc
  obtain ⟨⟨e, test⟩, he, hr⟩ := List.mem_filterMap.mp hu
  dsimp only at hr
  split at hr
  · cases hr
  cases hr
  unfold D4.inputs at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨e', he', heq⟩ := List.mem_map.mp he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨Or.inl rfl, hlast.symm, fun hc => by simp at hc,
      fun _ => ⟨D4.dart q0, D4.dart e', rfl, ?_, ?_⟩⟩
    · rw [D1.undart_dart, hvdec]; exact hq0_inc
    · rw [D1.undart_dart, hvdec]; exact ⟨fun _ => rfl, fun _ => mem_toList.mp he'⟩
  · obtain ⟨path', -, he'⟩ := List.mem_filterMap.mp he
    split at he'
    · rename_i v0 a0 rest' _
      split at he'
      · cases he'
      · rename_i hnot
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he')
        refine ⟨Or.inr ⟨rfl, rfl⟩, hlast.symm, fun hc => by simp at hc,
          fun _ => ⟨D4.dart q0, D4.dart (v0, a0), rfl, ?_, ?_⟩⟩
        · rw [D1.undart_dart, hvdec]; exact hq0_inc
        · rw [D1.undart_dart, hvdec]
          exact ⟨fun hm => absurd hm hnot, fun hlen => by simp at hlen⟩
    · cases he'

theorem atSlot_spec {wd i : ℕ} {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (h : q ∈ D4.atSlot L x w wd i name s) (hsh : D4.short q.1 = true) :
    ShortSpec x q.1 := by
  obtain ⟨ℓ, hℓ, t, ht, rfl⟩ := mem_atSlot h
  obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp ht
  obtain ⟨a, rfl, -⟩ := mem_alternatives hv
  obtain ⟨-, hch, -, hsite, hphase, hmio, hlegs, -⟩ := er_fields (er_of_mem_terms hu)
  have hshℓ : D4.short ℓ = true := by
    change D4.short t = true at hsh
    unfold D4.short at hsh ⊢
    rw [← hch]; exact hsh
  rcases List.mem_cons.mp hℓ with rfl | hℓ
  · simp [D4.short, D4.vacant] at hshℓ
  have hsℓ := outputs_spec hℓ
  unfold ShortSpec at hsℓ ⊢
  change (t.legs.length = 1 ∨ t.ch = .mat ∧ t.legs.length = 2) ∧
    t.site = (D4.mainLeg t).getLast? ∧
    (t.ch = .aux → ∃ e, t.phase = some e ∧
      D4.undart x e ∈ SC.Cover.incTags x.P.GS (ConcreteC.vDec x.P (t.site.getD 0))) ∧
    (t.ch = .mat → ∃ a b, t.matIO = some (a, b) ∧
      D4.undart x a ∈ SC.Cover.incTags x.P.GS (ConcreteC.vDec x.P (t.site.getD 0)) ∧
      (D4.undart x b ∈ SC.Cover.incTags x.P.GS (ConcreteC.vDec x.P (t.site.getD 0)) ↔
        t.legs.length = 1))
  rw [D4.mainLeg, hlegs, hch, hsite, hphase, hmio]
  exact hsℓ

end Spec

/-! ## 2. The physical label of a named row -/

section Named
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem trace_vertex (hw : x.P.live w) {j : ℕ} (hj : j ≤ x.t) :
    trace x w j = some (D6.vertex x w j) := by
  have hbare := (SC.KID.bare_path_simple x.P w).1 hw
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (SCStatic.Tr.bareRun_wpre_isSome x.P w hbare j hj)
  change x.P.bareRun (SCB25.wordPref w j hj) = some bs at hbs
  unfold trace D6.vertex SCB25.bareVtx
  rw [dif_pos hj, dif_pos hj, hbs]
  rfl

theorem roleNo_pos (r : Role) : 1 ≤ D4.roleNo r ∧ D4.roleNo r ≤ 3 := by
  cases r <;> simp [D4.roleNo]

/-- **The physical label of a named terminal row** is its own position and slot. -/
theorem physical_named (hw : x.P.live w) {I : IRec2 d} {q : D4.Inc d} {nm : TieName d}
    {s : Fin d} {u : x.V} {idx : D6.Index d x.t}
    (hnm : q.2.nm = some nm) (hs : q.1.slot = some s.val)
    (hidx : D6.index x I q = some idx)
    (hle_s : I.base.term.s ≤ q.1.pos) (hle_e : q.1.pos ≤ I.base.term.e) (he_lt : I.base.term.e < x.t)
    (hroot : D4.slotRoot x w q.1.pos s = some u)
    (hside : ∃ (hi : q.1.pos < x.t) (l : Fin (d - 1)),
      s = D2.sideSlot (AH.N.RD8S.slotL (letterAt w ⟨q.1.pos, hi⟩)) l) :
    D6.physical x w idx = some (q.1.pos, s) := by
  classical
  have hjlt : q.1.pos < x.t := by omega
  obtain ⟨hi_side, l, hsl⟩ := hside
  have hne_succ : s ≠ AH.N.RD8S.slotL (letterAt w ⟨q.1.pos, hjlt⟩) := by
    rw [hsl]; exact C1c.sideSlot_ne _ _
  have hreal : D6.realSide x w q.1.pos s := by
    refine ⟨?_, ?_, u, hroot, ?_, ?_⟩
    · rw [trace_vertex hw hjlt.le]; simp
    · unfold D6.departure AH.slotChron
      rw [dif_pos hjlt]
      intro heq
      exact hne_succ (Option.some.inj heq).symm
    · unfold D6.previous
      split_ifs with h0
      · simp
      · intro heq
        exact D1.slotRoot_ne_pred x w hroot (by omega) (Option.some.inj heq).symm
    · rw [trace_vertex hw hjlt]
      intro heq
      have hss := C1c.slot_of_root x w hw hjlt (hroot.trans (congrArg some (Option.some.inj heq).symm))
      exact hne_succ hss
  have hs_mem : s ∈ D6.sides x w q.1.pos := by
    unfold D6.sides; exact mem_filter.mpr ⟨mem_univ _, hreal⟩
  unfold D6.index at hidx
  rw [hs, hnm] at hidx
  dsimp only [bind, Option.bind] at hidx
  unfold D6.atFin at hidx
  split_ifs at hidx with h1 h2 h3 h4
  · simp only [Option.pure_def, Option.some.injEq] at hidx
    subst hidx
    unfold D6.physical D6.request
    dsimp only
    have hadd : I.base.term.s + (q.1.pos - I.base.term.s) = q.1.pos := by omega
    have hspan : q.1.pos - I.base.term.s < I.base.term.span := by
      unfold Rec.span; omega
    obtain ⟨hr1, -⟩ := roleNo_pos nm.role
    have hdiv : 0 < (D4.roleNo nm.role * (d + 2) + s.val) / (d + 2) := by
      rw [Nat.mul_comm (D4.roleNo nm.role), Nat.mul_add_div (by omega : 0 < d + 2)]
      exact Nat.add_pos_left (Nat.pos_of_ne_zero (by omega)) _
    have hmod : (D4.roleNo nm.role * (d + 2) + s.val) % (d + 2) = s.val := by
      rw [Nat.mul_add_mod_self_right]
      exact Nat.mod_eq_of_lt (by have := s.isLt; omega)
    rw [hadd, if_pos ⟨hjlt, hspan, hdiv⟩]
    unfold D6.atFin
    rw [hmod, dif_pos s.isLt]
    simp only [Option.bind_some, hs_mem, ↓reduceIte]

/-- A short change row with no (B22) face: its row value is `P7.atGap` with no finite stop. -/
theorem atDepth_atGap (η : Ω L p x) (I : IRec2 d) (i : D6.Index d x.t) (r : RowD)
    (hsh : D4.short r = true) (halt : r.alt = none) (n : ℕ) (e : D8.Deform d)
    (hn : n = D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i) :
    D8.atDepth L p x w η I { r with traj := legsEdgeCount r, term := .z4, rho := n } i n e =
      P7.atGap L p x w η i r e none := by
  subst hn
  unfold D8.atDepth P7.atGap
  dsimp only
  cases hch : r.ch <;> simp only [D4.short, hch] at hsh
  all_goals first | contradiction | (
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [D4.mainLeg, D8.endpoint, halt, D8.output, hch])

open scoped Classical in
/-- **`Vanishes` for a named short row** via `P7.recombine_terms`: it suffices that every stop mask
of positive law has `P7.atGap … none = 0`. -/
theorem vanishes_named (hd : 2 ≤ d) {c : List (Part d x.t)} {a k : ℕ} {P : Part d x.t}
    {q : D4.Inc d} {nm : TieName d}
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q)
    (hsh : D4.short q.1 = true) (hnm : q.2.nm = some nm)
    (hphys : ∀ s : Fin d, q.1.slot = some s.val → ∀ idx : D6.Index d x.t,
      D6.index x P.recd q = some idx → D6.physical x w idx = some (q.1.pos, s))
    (hzero : ∀ s : Fin d, q.1.slot = some s.val → ∀ (η : Ω L p x) (idx : D6.Index d x.t),
      D6.index x P.recd q = some idx →
      let ρ₀ := D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) idx
      let z := { er q.1 with traj := legsEdgeCount (er q.1), term := .z4, rho := ρ₀ }
      let req : D8.Request x := ⟨w, P.recd, swapInc q z, idx⟩
      ∀ B ∈ (D8.roots L x req).powerset,
        D8.stoppedProb L x req (P7.deliveries x w c) B ≠ 0 →
        P7.atGap L p x w η idx (er q.1)
          (if D8.possible L x req then some (D8.stopped L x req B, 1) else none) none = 0) :
    Vanishes L p x w c a k := by
  classical
  refine ⟨P, hP, q, hq, hsh, fun s hs η => ?_⟩
  cases hidx : D6.index x P.recd q with
  | none =>
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hp, -, hsl, -⟩ := er_fields (er_of_mem ht)
    split
    · unfold P7.averagedRow
      rw [index_swapInc P.recd q hp hsl, hidx]
    · rfl
  | some idx =>
    have hdir : q.2.nm.isNone = false := by rw [hnm]; rfl
    have hmenu : rowMenu L x w s q.2.nm.isNone q.1 = D4.terms L x w s false 0 (er q.1) := by
      unfold rowMenu
      rw [hdir]
      simp [D4.alternatives]
    rw [hmenu]
    have hmap : ((D4.terms L x w s false 0 (er q.1)).map fun t =>
        if winOK x w c t then P7.averagedRow L p x w η (P.recd, swapInc q t) (P7.deliveries x w c)
        else 0) =
      ((D4.terms L x w s false 0 (er q.1)).map fun t =>
        D8.multiplier x w q * P7.lawRow L p x w η P.recd idx (swapInc q t) (P7.deliveries x w c) 1) := by
      refine List.map_congr_left fun t ht => ?_
      obtain ⟨tm, rh, qr, rfl⟩ := S3w.terms_form ht
      set t' : RowD := { er q.1 with traj := legsEdgeCount (er q.1), term := tm, rho := rh, qry := qr } with ht'
      have halt : t'.alt = none := rfl
      have hforb : t'.forbWin = ∅ := by
        rw [← SC.KID.forbWinAlt_eq, halt]; rfl
      have hwin : winOK x w c t' := by
        rw [winOK_iff_marksOf, hforb]; exact Finset.disjoint_empty_right _
      rw [if_pos hwin]
      unfold P7.averagedRow
      dsimp only
      have hp' : t'.pos = q.1.pos := rfl
      have hs' : t'.slot = q.1.slot := rfl
      change (match D6.index x P.recd (swapInc q t') with
        | none => 0
        | some i => D8.multiplier x w (swapInc q t') *
            P7.lawRow L p x w η P.recd i (swapInc q t') (P7.deliveries x w c) 1) = _
      rw [index_swapInc P.recd q hp' hs', hidx, multiplier_swapInc q hp' hs']
    rw [hmap, List.sum_map_mul_left]
    have hph := hphys s hs idx hidx
    have hrec := P7.recombine_terms L p x w η P.recd idx hd s false 0 (er q.1)
      rfl hph (by simp) (by intro hc; change q.1.ch = .stop at hc; simp [D4.short, hc] at hsh)
      (swapInc q) (fun _ => rfl) (fun _ => P7.deliveries x w c) 1
    rw [hrec]
    set ρ₀ := D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) idx
    set z := { er q.1 with traj := legsEdgeCount (er q.1), term := .z4, rho := ρ₀ }
    set req : D8.Request x := ⟨w, P.recd, swapInc q z, idx⟩
    have hprobe : P7.lawProbe L p x η req (P7.deliveries x w c) 1 = 0 := by
      unfold P7.lawProbe
      refine Finset.sum_eq_zero fun B hB => ?_
      by_cases hprob : D8.stoppedProb L x req (P7.deliveries x w c) B = 0
      · simp [hprob]
      · have hat := hzero s hs η idx hidx B hB hprob
        have hdepth : D8.atDepth L p x w η P.recd req.inc.1 idx ρ₀
            (if D8.possible L x req then some (D8.stopped L x req B, 1) else none) =
            P7.atGap L p x w η idx (er q.1)
              (if D8.possible L x req then some (D8.stopped L x req B, 1) else none) none :=
          atDepth_atGap η P.recd idx (er q.1) hsh rfl ρ₀ _ rfl
        change (D8.stoppedProb L x req (P7.deliveries x w c) B : ℂ) *
          D8.atDepth L p x w η P.recd req.inc.1 idx ρ₀
            (if D8.possible L x req then some (D8.stopped L x req B, 1) else none) = 0
        rw [hdepth, hat, mul_zero]
    rw [hprobe, mul_zero]

end Named

/-! ## 3. Prefix positions of the layout -/

section Prefix
variable {x : Instc d} {w : Word d x.t}

/-- A prefix `leg.take k` (`2 ≤ k`) of the arm of a position of the layout is the arm of the prefix
position; its label is the decoded last vertex. -/
theorem prefix_pos {K : PhiConst2} {D : D8.SlotD x.V d} {e : D8.Deform d}
    {z : SC.Proj.Pos (d - 1)} {leg : List ℕ} {j k : ℕ}
    (hz : z ∈ SCShort.allPos (D8.layout x K D e))
    (harm : D8.arm x D z = some leg) (hk2 : 2 ≤ k) (hkle : k ≤ leg.length) :
    (z.take (k - 2)) ∈ SCShort.allPos (D8.layout x K D e) ∧
    (z.take (k - 2)).length + 1 = (leg.take k).length - 1 ∧
    CompT11.layLab D.c (z.take (k - 2)) =
      some (((leg.take k).getLast?.map (ConcreteC.vDec x.P)).getD (D6.vertex x w j)) := by
  unfold D8.arm at harm
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp harm
  obtain ⟨hAlen, hAget⟩ := D1.armOf_some hA
  have hk_le_A : k ≤ A.length := by simpa using hkle
  have hk2_le_z : k - 2 ≤ z.length := by omega
  have hpre : z.take (k - 2) <+: z := List.take_prefix _ _
  have hs_all : z.take (k - 2) ∈ SCShort.allPos (D8.layout x K D e) := by
    rcases mem_union.mp hz with hzn | hzl
    · exact mem_union_left _ (P7.altAgy.nodes_of_prefix hpre hzn)
    · by_cases heq : k - 2 = z.length
      · rw [heq, List.take_length]; exact hz
      · have hlt : k - 2 < z.length := by omega
        rcases List.eq_nil_or_concat z with rfl | ⟨α, a, rfl⟩
        · simp at hlt
        rw [List.concat_eq_append] at hzl hlt ⊢
        have hα_nd : α ∈ SC.Proj.nodes (D8.layout x K D e) := P7.altAgy.leaf_parent_mem_nodes hzl
        have htk : (α ++ [a]).take (k - 2) = α.take (k - 2) :=
          List.take_append_of_le_length (by simp at hlt; omega)
        rw [htk]
        exact mem_union_left _ (P7.altAgy.nodes_of_prefix (List.take_prefix _ _) hα_nd)
  have hslen : (z.take (k - 2)).length = k - 2 := List.length_take_of_le hk2_le_z
  have htklen : ((A.map ConcreteC.vEnc).take k).length = k := List.length_take_of_le hkle
  have hgetA := hAget (k - 2) hk2_le_z
  have hk1 : k - 2 + 1 = k - 1 := by omega
  rw [hk1] at hgetA
  have hlast_tk : ((A.map ConcreteC.vEnc).take k).getLast? = (A[k - 1]?).map ConcreteC.vEnc := by
    rw [List.getLast?_eq_getElem?, htklen, List.getElem?_take_of_lt (by omega), List.getElem?_map]
  obtain ⟨y, hy⟩ : ∃ y, A[k - 1]? = some y := ⟨A[k - 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  refine ⟨hs_all, by omega, ?_⟩
  rw [hlast_tk, hy]
  simp only [Option.map_some, Option.getD_some, ConcreteC.vDec_vEnc]
  exact hgetA.symm.trans hy

end Prefix

/-! ## 4. Deliveries and exemptions -/

section Deliveries
variable {x : Instc d} {w : Word d x.t}

/-- The role bit of a named row. -/
def roleBit (nm : TieName d) : Fin 2 := ⟨if nm.role = .oB then 1 else 0, by split_ifs <;> omega⟩

/-- **A named row of a part of the placement delivers `(v_o, role bit)`.** -/
theorem mem_deliveries {c : List (Part d x.t)} (i : Fin c.length) {q : D4.Inc d}
    {nm : TieName d} (hq : q ∈ D4.rows (D4.placed c i)) (hnm : q.2.nm = some nm) :
    (D6.vertex x w q.1.pos, roleBit nm) ∈ P7.deliveries x w c := by
  have hem : (q.1.pos, [(roleBit nm).val]) ∈ emissions x (c.get i) := by
    unfold emissions
    exact List.mem_filterMap.mpr ⟨q, hq, by simp [D5.emission, hnm, roleBit]⟩
  have hsent : D5.emEnc x w (q.1.pos, [(roleBit nm).val]) ∈ P7.sent x w c := by
    unfold P7.sent P7.emitsAt
    exact mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hem, rfl⟩)⟩
  have henc : D5.emEnc x w (q.1.pos, [(roleBit nm).val]) =
      Nat.pair (ConcreteC.vEnc (D6.vertex x w q.1.pos)) (roleBit nm).val := rfl
  unfold P7.deliveries
  refine mem_image.mpr ⟨D5.emEnc x w (q.1.pos, [(roleBit nm).val]), hsent, ?_⟩
  rw [henc]
  unfold D8.decodeLabel
  simp only [Nat.unpair_pair, ConcreteC.vDec_vEnc]
  exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt (roleBit nm).isLt))

/-- **A pivot distinct from every row position of the request's record is not exempt.** -/
theorem not_exempt (hw : x.P.live w) {req : D8.Request x} (hpath : req.path = w)
    {o : ℕ} (ho : o ≤ x.t) (b : Fin 2)
    (hne : ∀ y ∈ D4.rows req.recd, y.1.pos ≤ x.t ∧ y.1.pos ≠ o) :
    Nat.pair (ConcreteC.vEnc (D6.vertex x w o)) b.val ∉ D8.exempt x req := by
  unfold D8.exempt
  split_ifs with hnm
  · intro hmem
    obtain ⟨a, ha, heq⟩ := mem_image.mp hmem
    obtain ⟨y, hy, hyem⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp ha)
    unfold D5.emission at hyem
    obtain ⟨nm', hnm', rfl⟩ := Option.map_eq_some_iff.mp hyem
    rw [hpath] at heq
    unfold D5.emEnc at heq
    have hfst := (Nat.pair_eq_pair.mp heq).1
    have hv := D1.vEnc_inj hfst
    have hinj := (SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)).2.2.1
    exact (hne y hy).2 (hinj y.1.pos o (hne y hy).1 ho hv)
  · simp

end Deliveries

end CritFPTAS.CA1V2J.P7K.S1.G9
end
