import CritFPTAS.CA1V2_P7K_S1_1d
import CritFPTAS.CA1V2_P7K_S1_1c
import CritFPTAS.CA1V2_P7_alt_agy_FilterGeom

/-!
# CA-1 v2, P7K, Step 1, piece 1d, (G9) branch — helpers (`G9agy`)

Helper lemmas for `P7K.piece1dG9_proof_agy` (shortening.md:32–34, cover.md:62):
* `arms_edist_le`: graph distance along an arm of `D4.arms`.
* `atSlot_short_spec`: `legs`, `site`, `matIO`, `phase`, `incTags` invariants of short rows.
* `physical_index_named` and `vanishes_of_named`: `S1.Vanishes` bridge via `P7.recombine_terms`
  for named (O/P side) receiving rows.
* `arm_pos_of_take_node` / `arm_pos_of_take_leaf`: tree position of a leg prefix `leg.take k`.
* `mem_deliveries_of_nm` / `not_mem_exempt_of_disj`: ordinary pivot emission into `P7.deliveries`
  and non-exemption in `D8.exempt` for another part.
* `g9_of_stoppedProb_back`: backward-pivot (`o < j`) companion to `P7.altAgy.g9_of_stoppedProb`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1.G9agy

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SCCutsPre (Cut IsCut IsBal)
open CritFPTAS.CA1V2J.P7.altAgy

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## 1. Graph distance along an arm of `D4.arms` -/

section ArmDist
variable (x : Instc d)

theorem routes_edist_le : ∀ (n : ℕ) (u : x.V) (pre : List x.V) (z : x.V),
    x.P.GS.edist u z ≤ (pre.length : ℕ∞) →
    ∀ path ∈ D4.routes x false n pre z,
      x.P.GS.edist u (path.getLast?.getD x.P.root) ≤ ((path.length - 1 : ℕ) : ℕ∞)
  | 0, u, pre, z, hed, path, hp => by
    simp only [D4.routes, List.mem_singleton] at hp
    subst hp
    simp only [List.getLast?_concat, Option.getD_some, List.length_append, List.length_singleton,
      Nat.add_sub_cancel]
    exact hed
  | n + 1, u, pre, z, hed, path, hp => by
    simp only [D4.routes] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp only [List.getLast?_concat, Option.getD_some, List.length_append, List.length_singleton,
        Nat.add_sub_cancel]
      exact hed
    · obtain ⟨y, hy_nb, hy⟩ := List.mem_flatMap.mp hp
      split at hy
      · simp at hy
      · have hadj : x.P.GS.Adj z y := (SimpleGraph.mem_neighborFinset x.P.GS z y).mp (mem_toList.mp hy_nb)
        have hstep : x.P.GS.edist z y ≤ 1 := by
          simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
        have hed' : x.P.GS.edist u y ≤ ((pre ++ [z]).length : ℕ∞) := by
          calc x.P.GS.edist u y
              ≤ x.P.GS.edist u z + x.P.GS.edist z y := SimpleGraph.edist_triangle
            _ ≤ (pre.length : ℕ∞) + 1 := add_le_add hed hstep
            _ = ((pre ++ [z]).length : ℕ∞) := by simp
        exact routes_edist_le n u (pre ++ [z]) y hed' path hy

theorem arms_edist_le (w : Word d x.t) (hw : x.P.live w) {i : ℕ} (hi : i ≤ x.t) {s : Fin d}
    {path : List x.V} (hp : path ∈ D4.arms x w i s false) :
    x.P.GS.edist (D6.vertex x w i) (path.getLast?.getD x.P.root) ≤ ((path.length - 1 : ℕ) : ℕ∞) := by
  unfold D4.arms at hp
  cases hr : D4.slotRoot x w i s with
  | none => rw [hr] at hp; simp at hp
  | some y =>
    rw [hr] at hp
    have hadj : x.P.GS.Adj (D6.vertex x w i) y := slotRoot_adj x w hw hi hr
    have hed : x.P.GS.edist (D6.vertex x w i) y ≤ (([D6.vertex x w i]).length : ℕ∞) := by
      simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    exact routes_edist_le x _ (D6.vertex x w i) [D6.vertex x w i] y hed path hp

end ArmDist

/-! ## 2. Short-row specification for `D4.outputs` and `D4.atSlot` -/

section ShortSpec
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

/-- Exact structural invariants of a short row (`ch ∈ {.phys, .aux, .mat}`). -/
def ShortRowSpec (x : Instc d) (r : RowD) : Prop :=
  (r.legs.length = 1 ∨ (r.ch = .mat ∧ r.legs.length = 2)) ∧
  r.site = (D4.mainLeg r).getLast? ∧
  (r.ch = .aux → ∃ e, r.phase = some e ∧
    D4.undart x e ∈ SC.Cover.incTags x.P.GS (ConcreteC.vDec x.P (r.site.getD 0))) ∧
  (r.ch = .mat → ∃ a b, r.matIO = some (a, b) ∧
    D4.undart x a ∈ SC.Cover.incTags x.P.GS (ConcreteC.vDec x.P (r.site.getD 0)) ∧
    (D4.undart x b ∈ SC.Cover.incTags x.P.GS (ConcreteC.vDec x.P (r.site.getD 0)) ↔
      r.legs.length = 1))

theorem ShortRowSpec.of_same {q0 q : D4.Inc d} (h : S3w.Same q0 q)
    (hs : ShortRowSpec x q0.1) : ShortRowSpec x q.1 := by
  unfold ShortRowSpec at hs ⊢
  rw [D4.mainLeg, S3w.Same.legs h, S3w.Same.ch h, S3w.Same.site h, S3w.Same.phase h,
    S3w.Same.matIO h]
  exact hs

theorem ShortRowSpec.of_er {r : RowD} (hs : ShortRowSpec x r) : ShortRowSpec x (er r) := hs

theorem outputs_short_spec {i : ℕ} {s : Fin d} {r : RowD} (h : r ∈ D4.outputs x w i s) :
    ShortRowSpec x r := by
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
  · unfold ShortRowSpec
    refine ⟨Or.inl rfl, ?_, fun hc => by simp [D4.vacant] at hc, fun hc => by simp [D4.vacant] at hc⟩
    exact hlast.symm
  obtain ⟨q0, hq0, hu⟩ := List.mem_flatMap.mp ha
  have hq0_inc : q0 ∈ SC.Cover.incTags x.P.GS z := mem_toList.mp hq0
  rcases List.mem_cons.mp hu with rfl | hu
  · unfold ShortRowSpec
    refine ⟨Or.inl rfl, ?_, fun _ => ⟨D4.dart q0, rfl, ?_⟩, fun hc => by simp at hc⟩
    · exact hlast.symm
    · rw [D1.undart_dart, hvdec]; exact hq0_inc
  obtain ⟨⟨e, test⟩, he, hr⟩ := List.mem_filterMap.mp hu
  dsimp only at hr
  split at hr
  · cases hr
  cases hr
  unfold D4.inputs at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨e', he', heq⟩ := List.mem_map.mp he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    unfold ShortRowSpec
    refine ⟨Or.inl rfl, ?_, fun hc => by simp at hc, fun _ => ⟨D4.dart q0, D4.dart e', rfl, ?_, ?_⟩⟩
    · exact hlast.symm
    · rw [D1.undart_dart, hvdec]; exact hq0_inc
    · rw [D1.undart_dart, hvdec]; exact ⟨fun _ => rfl, fun _ => mem_toList.mp he'⟩
  · obtain ⟨path', -, he'⟩ := List.mem_filterMap.mp he
    split at he'
    · rename_i v0 a0 rest' _
      split at he'
      · cases he'
      · rename_i hnot
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he')
        unfold ShortRowSpec
        refine ⟨Or.inr ⟨rfl, rfl⟩, ?_, fun hc => by simp at hc,
          fun _ => ⟨D4.dart q0, D4.dart (v0, a0), rfl, ?_, ?_⟩⟩
        · exact hlast.symm
        · rw [D1.undart_dart, hvdec]; exact hq0_inc
        · rw [D1.undart_dart, hvdec]
          exact ⟨fun hm => absurd hm hnot, fun hlen => by simp at hlen⟩
    · cases he'

theorem atSlot_short_spec {wd i : ℕ} {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (h : q ∈ D4.atSlot L x w wd i name s) (hsh : D4.short q.1 = true) :
    ShortRowSpec x q.1 := by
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
  have hsℓ := outputs_short_spec hℓ
  unfold ShortRowSpec at hsℓ ⊢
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

end ShortSpec

/-! ## 3. Named-row (`O`/`P` side) physical index and `Vanishes` bridge -/

section NamedBridge
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem trace_eq_some_vertex (hw : x.P.live w) {j : ℕ} (hj : j ≤ x.t) :
    trace x w j = some (D6.vertex x w j) := by
  have hbare := (SC.KID.bare_path_simple x.P w).1 hw
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (SCStatic.Tr.bareRun_wpre_isSome x.P w hbare j hj)
  change x.P.bareRun (SCB25.wordPref w j hj) = some bs at hbs
  unfold trace D6.vertex SCB25.bareVtx
  rw [dif_pos hj, dif_pos hj, hbs]
  rfl

theorem roleNo_bounds (r : Role) : 1 ≤ D4.roleNo r ∧ D4.roleNo r ≤ 3 := by
  cases r <;> simp [D4.roleNo]

/-- For a named short terminal row `q` on a live path `w`, `D6.index x I q = some idx`
resolves physically to `some (q.1.pos, s)`. -/
theorem physical_index_named (hw : x.P.live w) {I : IRec2 d} {q : D4.Inc d} {nm : TieName d}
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
    · rw [trace_eq_some_vertex hw hjlt.le]; simp
    · unfold D6.departure AH.slotChron
      rw [dif_pos hjlt]
      intro heq
      exact hne_succ (Option.some.inj heq).symm
    · unfold D6.previous
      split_ifs with h0
      · simp
      · intro heq
        exact D1.slotRoot_ne_pred x w hroot (by omega) (Option.some.inj heq).symm
    · rw [trace_eq_some_vertex hw hjlt]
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
    obtain ⟨hr1, -⟩ := roleNo_bounds nm.role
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

theorem atDepth_eq_atGap_none (η : Ω L p x) (I : IRec2 d) (i : D6.Index d x.t) (r : RowD)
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
/-- **`Vanishes` for a named short row** (`q.2.nm = some nm`), via `P7.recombine_terms`:
it suffices that every threshold mask `B` with `stoppedProb ≠ 0` has `P7.atGap ... none = 0`. -/
theorem vanishes_of_named (hd : 2 ≤ d) {c : List (Part d x.t)} {a k : ℕ} {P : Part d x.t}
    {q : D4.Inc d} {nm : TieName d}
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q)
    (hsh : D4.short q.1 = true) (hnm : q.2.nm = some nm)
    (hphys_all : ∀ s : Fin d, q.1.slot = some s.val → ∀ idx : D6.Index d x.t,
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
      have halt : ({ er q.1 with traj := legsEdgeCount (er q.1), term := tm, rho := rh, qry := qr } : RowD).alt = none := rfl
      have hforb : ({ er q.1 with traj := legsEdgeCount (er q.1), term := tm, rho := rh, qry := qr } : RowD).forbWin = ∅ := by
        rw [← SC.KID.forbWinAlt_eq, halt]; rfl
      have hwin : winOK x w c { er q.1 with traj := legsEdgeCount (er q.1), term := tm, rho := rh, qry := qr } := by
        rw [winOK_iff_marksOf, hforb]; exact Finset.disjoint_empty_right _
      rw [if_pos hwin]
      unfold P7.averagedRow
      dsimp only
      let t' : RowD := { er q.1 with traj := legsEdgeCount (er q.1), term := tm, rho := rh, qry := qr }
      have hp' : t'.pos = q.1.pos := rfl
      have hs' : t'.slot = q.1.slot := rfl
      change (match D6.index x P.recd (swapInc q t') with
        | none => 0
        | some i => D8.multiplier x w (swapInc q t') *
            P7.lawRow L p x w η P.recd i (swapInc q t') (P7.deliveries x w c) 1) = _
      rw [index_swapInc P.recd q hp' hs', hidx, multiplier_swapInc q hp' hs']
    rw [hmap, List.sum_map_mul_left]
    have hphys := hphys_all s hs idx hidx
    have hrec := P7.recombine_terms L p x w η P.recd idx hd s false 0 (er q.1)
      rfl hphys (by simp) (by intro hc; change q.1.ch = .stop at hc; simp [D4.short, hc] at hsh)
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
          atDepth_eq_atGap_none η P.recd idx (er q.1) hsh rfl ρ₀ _ rfl
        change (D8.stoppedProb L x req (P7.deliveries x w c) B : ℂ) *
          D8.atDepth L p x w η P.recd req.inc.1 idx ρ₀
            (if D8.possible L x req then some (D8.stopped L x req B, 1) else none) = 0
        rw [hdepth, hat, mul_zero]
    rw [hprobe, mul_zero]

end NamedBridge

/-! ## 4. Tree position of a leg prefix `leg.take k` -/

section PrefixPos
variable {x : Instc d} {w : Word d x.t}

/-- A leg prefix `leg.take k` (`2 ≤ k ≤ leg.length`) of an interior node's arm `D8.arm x D z = some leg`
corresponds to the prefix tree position `s = z.take (k - 2) ∈ allPos (layout)`. -/
theorem arm_pos_of_take_node {K : PhiConst2} {D : D8.SlotD x.V d} {e : D8.Deform d}
    {z : SC.Proj.Pos (d - 1)} {leg : List ℕ} {j k : ℕ}
    (hz : z ∈ SC.Proj.nodes (D8.layout x K D e))
    (harm : D8.arm x D z = some leg) (hk2 : 2 ≤ k) (hkle : k ≤ leg.length) :
    let s := z.take (k - 2)
    s <+: z ∧ s ∈ SCShort.allPos (D8.layout x K D e) ∧
    s.length + 1 = (leg.take k).length - 1 ∧
    CompT11.layLab D.c s = some (((leg.take k).getLast?.map (ConcreteC.vDec x.P)).getD (D6.vertex x w j)) := by
  unfold D8.arm at harm
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp harm
  obtain ⟨hAlen, hAget⟩ := D1.armOf_some hA
  have hk_le_A : k ≤ A.length := by simpa using hkle
  have hk2_le_z : k - 2 ≤ z.length := by omega
  set s := z.take (k - 2)
  have hpre : s <+: z := List.take_prefix _ _
  have hs_nd : s ∈ SC.Proj.nodes (D8.layout x K D e) := nodes_of_prefix hpre hz
  have hslen : s.length = k - 2 := List.length_take_of_le hk2_le_z
  have htklen : ((A.map ConcreteC.vEnc).take k).length = k :=
    List.length_take_of_le hkle
  have hgetA := hAget (k - 2) hk2_le_z
  have hk1 : k - 2 + 1 = k - 1 := by omega
  rw [hk1] at hgetA
  have hlast_tk : ((A.map ConcreteC.vEnc).take k).getLast? = (A[k - 1]?).map ConcreteC.vEnc := by
    rw [List.getLast?_eq_getElem?, htklen, List.getElem?_take_of_lt (by omega), List.getElem?_map]
  have hA_some : ∃ y, A[k - 1]? = some y := ⟨A[k - 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨y, hy⟩ := hA_some
  refine ⟨hpre, mem_union_left _ hs_nd, by omega, ?_⟩
  rw [hlast_tk, hy]
  simp only [Option.map_some, Option.getD_some, ConcreteC.vDec_vEnc]
  exact hgetA.symm.trans hy

/-- A leg prefix `leg.take k` (`2 ≤ k ≤ leg.length`) of a terminal leaf's arm `D8.arm x D γ = some leg`
corresponds to the prefix tree position `s = γ.take (k - 2) ∈ allPos (layout)`. -/
theorem arm_pos_of_take_leaf {K : PhiConst2} {D : D8.SlotD x.V d} {e : D8.Deform d}
    {γ : SC.Proj.Pos (d - 1)} {leg : List ℕ} {j k : ℕ}
    (hγ : γ ∈ SC.Proj.leaves (D8.layout x K D e))
    (harm : D8.arm x D γ = some leg) (hk2 : 2 ≤ k) (hkle : k ≤ leg.length) :
    let s := γ.take (k - 2)
    s <+: γ ∧ s ∈ SCShort.allPos (D8.layout x K D e) ∧
    s.length + 1 = (leg.take k).length - 1 ∧
    CompT11.layLab D.c s = some (((leg.take k).getLast?.map (ConcreteC.vDec x.P)).getD (D6.vertex x w j)) := by
  unfold D8.arm at harm
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp harm
  obtain ⟨hAlen, hAget⟩ := D1.armOf_some hA
  have hk_le_A : k ≤ A.length := by simpa using hkle
  have hk2_le_γ : k - 2 ≤ γ.length := by omega
  set s := γ.take (k - 2)
  have hpre : s <+: γ := List.take_prefix _ _
  have hs_all : s ∈ SCShort.allPos (D8.layout x K D e) := by
    by_cases heq : k - 2 = γ.length
    · have hsγ : s = γ := by rw [show s = γ.take γ.length by rw [← heq], List.take_length]
      rw [hsγ]; exact mem_union_right _ hγ
    · have hlt : k - 2 < γ.length := by omega
      have hne : γ ≠ [] := fun h0 => by rw [h0] at hlt; simp at hlt
      rcases List.eq_nil_or_concat γ with rfl | ⟨α, a, rfl⟩
      · exact absurd rfl hne
      rw [List.concat_eq_append] at hγ hlt
      have hα_nd : α ∈ SC.Proj.nodes (D8.layout x K D e) := leaf_parent_mem_nodes hγ
      have htk : (α ++ [a]).take (k - 2) = α.take (k - 2) :=
        List.take_append_of_le_length (by simp at hlt; omega)
      exact mem_union_left _ (by
        dsimp only [s]
        rw [List.concat_eq_append, htk]
        exact nodes_of_prefix (List.take_prefix _ _) hα_nd)
  have hslen : s.length = k - 2 := List.length_take_of_le hk2_le_γ
  have htklen : ((A.map ConcreteC.vEnc).take k).length = k :=
    List.length_take_of_le hkle
  have hgetA := hAget (k - 2) hk2_le_γ
  have hk1 : k - 2 + 1 = k - 1 := by omega
  rw [hk1] at hgetA
  have hlast_tk : ((A.map ConcreteC.vEnc).take k).getLast? = (A[k - 1]?).map ConcreteC.vEnc := by
    rw [List.getLast?_eq_getElem?, htklen, List.getElem?_take_of_lt (by omega), List.getElem?_map]
  obtain ⟨y, hy⟩ : ∃ y, A[k - 1]? = some y := ⟨A[k - 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  refine ⟨hpre, hs_all, by omega, ?_⟩
  rw [hlast_tk, hy]
  simp only [Option.map_some, Option.getD_some, ConcreteC.vDec_vEnc]
  exact hgetA.symm.trans hy

end PrefixPos

/-! ## 5. Ordinary pivot emission into `P7.deliveries` and non-exemption in `D8.exempt` -/

section Deliveries
variable {x : Instc d} {w : Word d x.t}

/-- A named row `q` of a part of `c` delivers `(D6.vertex x w q.1.pos, b)` into `P7.deliveries x w c`. -/
theorem mem_deliveries_of_nm {c : List (Part d x.t)} (i : Fin c.length) {q : D4.Inc d}
    {nm : TieName d} (hq : q ∈ D4.rows (D4.placed c i)) (hnm : q.2.nm = some nm) :
    let b : Fin 2 := ⟨if nm.role = .oB then 1 else 0, by split_ifs <;> omega⟩
    (D6.vertex x w q.1.pos, b) ∈ P7.deliveries x w c ∧
    Nat.pair (ConcreteC.vEnc (D6.vertex x w q.1.pos)) b.val =
      D5.emEnc x w (q.1.pos, [b.val]) := by
  intro b
  have hem : (q.1.pos, [b.val]) ∈ emissions x (c.get i) := by
    unfold emissions
    exact List.mem_filterMap.mpr ⟨q, hq, by simp [D5.emission, hnm, b]⟩
  have hsent : D5.emEnc x w (q.1.pos, [b.val]) ∈ P7.sent x w c := by
    unfold P7.sent P7.emitsAt
    exact mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hem, rfl⟩)⟩
  have henc : D5.emEnc x w (q.1.pos, [b.val]) =
      Nat.pair (ConcreteC.vEnc (D6.vertex x w q.1.pos)) b.val := rfl
  refine ⟨?_, henc.symm⟩
  unfold P7.deliveries
  refine mem_image.mpr ⟨D5.emEnc x w (q.1.pos, [b.val]), hsent, ?_⟩
  rw [henc]
  unfold D8.decodeLabel
  simp only [Nat.unpair_pair, ConcreteC.vDec_vEnc]
  refine Prod.ext rfl (Fin.ext ?_)
  exact Nat.mod_eq_of_lt b.isLt

/-- An ordinary pivot `o` distinct from every row position of `req.recd` is never in `D8.exempt x req`. -/
theorem not_mem_exempt_of_ne_pos (hw : x.P.live w) {req : D8.Request x} (hpath : req.path = w)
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

/-! ## 6. Backward-pivot (`o < j`) `(G9)` slope bound -/

section G9Back

private theorem z1W_le_single' {T0 : PTree (d - 1)} {Blast o : ℕ} {lam : ℝ}
    {P₁ P₂ : SC.Proj.Pos (d - 1) → ℕ → Prop} {p0 : SC.Proj.Pos (d - 1)}
    (himp : ∀ y ∈ SCShort.subPos T0 p0, P₁ y o → P₂ y 0) :
    SCShort.z1W d Blast lam T0 {o} (fun _ => 1) P₁ p0 ≤
    SCShort.z1W d Blast lam T0 {0} (fun _ => 1) P₂ p0 := by
  classical
  unfold SCShort.z1W
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) (by positivity)
  simp only [Finset.sum_singleton, Nat.cast_one, one_mul]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (himp y hy h1) h2
  · exact Real.rpow_nonneg (Nat.cast_nonneg d) _
  · exact le_rfl

private theorem z1W_nonneg' {T0 : PTree (d - 1)} {Blast : ℕ} {lam : ℝ}
    {Ostar : Finset ℕ} {mult : ℕ → ℕ} {P : SC.Proj.Pos (d - 1) → ℕ → Prop}
    (p0 : SC.Proj.Pos (d - 1)) :
    0 ≤ SCShort.z1W d Blast lam T0 Ostar mult P p0 := by
  classical
  unfold SCShort.z1W
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun o _ => ?_)
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  · exact le_rfl

private theorem tree_prefix_edist_le' {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u : V} {T0 : PTree (d - 1)} (R : SC.Proj.Realize G u T0)
    {s y : SC.Proj.Pos (d - 1)} {ws wy : V}
    (hs : s ∈ SCShort.allPos T0) (hpref : y <+: s)
    (hws : R.lab s = some ws) (hwy : R.lab y = some wy) :
    G.edist wy ws ≤ ((s.length - y.length : ℕ) : ℕ∞) := by
  obtain ⟨δ, rfl⟩ := hpref
  rw [List.length_append, Nat.add_sub_cancel_left]
  induction δ using List.reverseRecOn generalizing ws with
  | nil =>
    simp only [List.append_nil, List.length_nil, Nat.cast_zero] at hws ⊢
    rw [Option.some.inj (hwy.symm.trans hws), SimpleGraph.edist_self]
  | append_singleton δ' a ih =>
    have hpar_nd : y ++ δ' ∈ SC.Proj.nodes T0 := by
      have hmem : (y ++ δ') ++ [a] ∈ SCShort.allPos T0 := by simpa [List.append_assoc] using hs
      rcases mem_union.mp hmem with hnd | hlf
      · exact nodes_of_prefix (List.prefix_append _ _) hnd
      · exact leaf_parent_mem_nodes hlf
    obtain ⟨wp, hwp⟩ := Option.isSome_iff_exists.mp (R.node_some _ hpar_nd)
    have hstep : G.Adj wp ws := R.adj (y ++ δ') hpar_nd a wp ws hwp (by simpa [List.append_assoc] using hws)
    have h1 := ih (mem_union_left _ hpar_nd) hwp
    have h2 : G.edist wp ws ≤ 1 := by
      simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons hstep SimpleGraph.Walk.nil)
    calc G.edist wy ws ≤ G.edist wy wp + G.edist wp ws := SimpleGraph.edist_triangle
      _ ≤ (δ'.length : ℕ∞) + 1 := add_le_add h1 h2
      _ = (((δ' ++ [a]).length : ℕ) : ℕ∞) := by simp

private theorem weight_lt_th_of_isRegOf' {L0 b0 : ℕ} {T0 : PTree (d - 1)}
    {W θ : SC.Proj.Pos (d - 1) → ℝ} {v' : SC.Proj.Pos (d - 1)}
    (hreg : SC.Proj.isRegOf L0 b0 T0 (SCShort.stoppedFn L0 b0 T0 W θ) v' = true) :
    W v' < θ v' := by
  classical
  let sp := SCShort.stoppedFn L0 b0 T0 W θ
  have hnot_sp : ∀ q0 ∈ SCShort.regRootsT0 L0 b0 T0, q0 <+: v' → sp q0 = false := by
    intro q0 hq0 hpref
    by_cases heq : q0 = v'
    · subst heq; exact (isRegOf_not_stopped hreg).1
    · unfold SCShort.regRootsT0 at hq0
      obtain ⟨⟨q1, knd⟩, hq1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq0)
      have hqlay := (List.mem_filter.mp hq1).1
      exact (isRegOf_not_stopped hreg).2 q1 knd hqlay hpref heq
  have hv'_mem : v' ∈ SCShort.regRootsT0 L0 b0 T0 := by
    have hlay := isRegOf_mem_layoutT0 hreg
    unfold SCShort.regRootsT0
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v', PieceKind.regular),
      List.mem_filter.mpr ⟨hlay, by simp⟩, rfl⟩)
  have hlt_all : ∀ k (q0 : SC.Proj.Pos (d - 1)), q0.length = k →
      q0 ∈ SCShort.regRootsT0 L0 b0 T0 → q0 <+: v' → W q0 < θ q0 := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro q0 hq0k hq0 hpref
      by_contra hge; push Not at hge
      have hreach : SCShort.isReached L0 b0 T0 W θ q0 := by
        refine ⟨hq0, fun q' hq' hpre' hne' => ?_⟩
        have hlen_lt : q'.length < k := by
          rw [← hq0k]
          exact lt_of_le_of_ne hpre'.length_le (fun heq => hne' (hpre'.eq_of_length heq))
        exact ih q'.length hlen_lt q' rfl hq' (hpre'.trans hpref)
      have hin : q0 ∈ SCShort.stopSet L0 b0 T0 W θ :=
        mem_filter.mpr ⟨hq0, hreach, hge⟩
      have hspT : sp q0 = true := stoppedFn_eq_true_iff.mpr hin
      have hspF := hnot_sp q0 hq0 hpref
      rw [hspT] at hspF; cases hspF
  exact hlt_all v'.length v' rfl hv'_mem List.prefix_rfl

open scoped Classical in
/-- **`(G9)` slope bound when the issuing ordinary pivot `o` is strictly before the receiving
position `j`** (`o < j`): no `(K4)` stop is needed, because a backward backbone segment
`bbSeg v j o` starts with `v (j - 1)`, which no slot arm can take. -/
theorem g9_of_stoppedProb_back (hd : 2 ≤ d)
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
      (if D8.possible L x req then some (D8.stopped L x req B, 1) else none)))
    (hslab : CompT11.layLab (D8.tree x req).c s = some ws)
    {m_arm : ℕ}
    (hdist : ∃ ds : ℕ, x.P.GS.edist ws (D6.vertex x w o) = (ds : ℕ∞) ∧
      ds ≤ m_arm + L.block.Dc) :
    SC.Phi.Filter.FGeom.FG9s L.block.S9 L.block.K9 m_arm (s.length + 1) := by
  classical
  let K := D6.Grid L p x
  have hL : 1 ≤ K.Lblk := hK.2.1
  have hB_le : Probe2Layout.Blast K.Lblk K.bblk ≤ K.Blast := hK.2.2.1
  have hp : ProbeG9.ParamOK K.deltaZ1 K.omegaK4 := hK.param
  have ho : o ≤ x.t := by omega
  have ho_ne : o ≠ j := by omega
  have hadj : x.P.GS.Adj (D6.vertex x w j) u₀ := slotRoot_adj x w hw hj hroot
  have htree_eq : D8.tree x req = D8.slot x w req.idx req.inc.1.rho := by
    unfold D8.tree; rw [hpath]
  obtain ⟨hDu, hcut, _, hbal, hreal⟩ :=
    htree_eq ▸ slot_geom x w hd req.idx hphys hroot hadj hwt hrho
  let T0 := D8.T0D (D8.tree x req)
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
    by_cases hp0 : D8.possible L x req <;>
      simp [T0, sp, hp0, D8.layout, CompT11.shortAt_false_t11]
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
      have hWD_lt : W_D v' < θ v' := weight_lt_th_of_isRegOf' hv'
      obtain ⟨b, hb_mem, hb_nexp⟩ := hreach_o hposs
      have hmass_le : D8.massAt L x req v' (D6.vertex x w o, b) ≤ W_D v' := by
        refine Finset.single_le_sum (fun a _ => ?_) hb_mem
        unfold D8.massAt; split_ifs
        · exact le_rfl
        · exact z1W_nonneg' v'
      have hmass_eq : D8.massAt L x req v' (D6.vertex x w o, b) =
          SCShort.z1W d K.Blast (D8.decay L) T0 {0} (fun _ => 1)
            (fun y _ => D8.witness L x req y (D6.vertex x w o)) v' := by
        unfold D8.massAt; rw [if_neg hb_nexp]; rfl
      have hwit_le : SCShort.z1W d K.Blast (D8.decay L) T0 {o} (fun _ => 1)
          (SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R) v' ≤
          SCShort.z1W d K.Blast (D8.decay L) T0 {0} (fun _ => 1)
            (fun y _ => D8.witness L x req y (D6.vertex x w o)) v' :=
        z1W_le_single' fun y _ hwit =>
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
      unfold T0 D8.T0D CompT11.layT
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
    tree_prefix_edist_le' R hs_T0 hy_pref hslab hwy
  have hreach_yw : x.P.GS.Reachable wy ws :=
    SimpleGraph.edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed_yw)
  have hreach_wy : x.P.GS.Reachable wy (D6.vertex x w o) := hreach_yw.trans hreach_ws
  have hfin_wy : x.P.GS.edist wy (D6.vertex x w o) ≠ ⊤ :=
    SimpleGraph.edist_ne_top_iff_reachable.mpr hreach_wy
  obtain ⟨dy, hdy⟩ : ∃ dy : ℕ, x.P.GS.edist wy (D6.vertex x w o) = (dy : ℕ∞) :=
    ⟨(x.P.GS.edist wy (D6.vertex x w o)).toNat, (ENat.natCast_toNat hfin_wy).symm⟩
  have hylen_le : y.length ≤ s.length := hy_pref.length_le
  have htri_nat : dy ≤ ds + (s.length - y.length) := by
    have hed_tri : x.P.GS.edist wy (D6.vertex x w o) ≤
        x.P.GS.edist ws (D6.vertex x w o) + ((s.length - y.length : ℕ) : ℕ∞) := by
      calc x.P.GS.edist wy (D6.vertex x w o)
          ≤ x.P.GS.edist wy ws + x.P.GS.edist ws (D6.vertex x w o) := SimpleGraph.edist_triangle
        _ ≤ ((s.length - y.length : ℕ) : ℕ∞) + x.P.GS.edist ws (D6.vertex x w o) := add_le_add hed_yw le_rfl
        _ = x.P.GS.edist ws (D6.vertex x w o) + ((s.length - y.length : ℕ) : ℕ∞) := add_comm _ _
    rw [hdy, hds_eq] at hed_tri
    exact_mod_cast hed_tri
  have hdist_ineq : K.deltaZ1 * ((s.length + 1 : ℕ) : ℝ) - ProbeG9.CZ K.deltaZ1 (K.Blast + 1) ≤ (ds : ℝ) := by
    have hδ0 : 0 ≤ K.deltaZ1 := hp.pos.le
    have hδ1 : K.deltaZ1 < 1 := by linarith [hp.two_le, hp.lt_quarter]
    have hdisp : (s.length + 1 : ℝ) ≤ (y.length + 1 : ℝ) + (K.Blast + 1 : ℝ) := by
      have : s.length + 1 ≤ y.length + 1 + (K.Blast + 1) := by omega
      exact_mod_cast this
    have htri' : (dy : ℝ) ≤ (ds : ℝ) + ((s.length - y.length : ℕ) : ℝ) := by exact_mod_cast htri_nat
    have hsub_cast : ((s.length - y.length : ℕ) : ℝ) = (s.length : ℝ) - (y.length : ℝ) :=
      Nat.cast_sub hylen_le
    unfold ProbeG9.CZ
    by_cases hy0 : y = []
    · have hyl0 : y.length = 0 := by rw [hy0]; rfl
      have hsr : (s.length + 1 : ℝ) ≤ 1 + (K.Blast + 1 : ℝ) := by rw [hyl0] at hdisp; simpa using hdisp
      have : K.deltaZ1 * ((s.length + 1 : ℕ) : ℝ) ≤ K.deltaZ1 * (1 + (K.Blast + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by push_cast; linarith) hδ0
      have hds0 : (0 : ℝ) ≤ (ds : ℝ) := Nat.cast_nonneg _
      have hh0 : (0 : ℝ) ≤ ((K.Blast + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at this ⊢
      nlinarith
    · -- `y ≠ []`: show `K.deltaZ1 * (y.length + 1) < dy` directly!
      have hSL : K.deltaZ1 * ((y.length + 1 : ℕ) : ℝ) < (dy : ℝ) := by
        by_contra hle; push Not at hle
        have hk_pos : 1 ≤ k := by
          cases hk_eq : k with
          | zero => exfalso; apply hy0; rw [hy_def, hk_eq, Nat.zero_mul, List.take_zero]
          | succ _ => omega
        let v' := y.take ((k - 1) * K.Lblk)
        have hv'_reg : SC.Proj.isRegOf K.Lblk K.bblk T0 sp v' = true := hy_reg_anc (k - 1) (by omega)
        have hv'_len : v'.length = (k - 1) * K.Lblk :=
          List.length_take_of_le (by rw [hy_len]; exact Nat.mul_le_mul_right _ (by omega))
        have hv'_diff : y.length - v'.length = K.Lblk := by
          rw [hy_len, hv'_len]
          cases hk_eq : k with
          | zero => omega
          | succ k' => simp [Nat.add_mul]
        obtain ⟨arm, harm_eq, hwalk, hnd, hhd, halen, _, hlast, _, hne_prev, _⟩ :=
          arm_props_node x w hw hj hroot (hDu ▸ hcut) (hDu ▸ hreal) hy_nd
        obtain ⟨hkwk, hkhd, hklt, hklen_ed, hknd⟩ := geodesic_isGeoMap x wy (D6.vertex x w o) hreach_wy
        have hcj := SCShort.cancel_join x.P.GS arm (D8.geodesic x wy (D6.vertex x w o))
          (D6.vertex x w j) wy (D6.vertex x w o)
          hwalk hnd hhd (hlast.trans hwy) hkwk hknd hkhd hklt
        set jc := (SCShort.cancelJoin arm (D8.geodesic x wy (D6.vertex x w o))).1
        set W := (SCShort.cancelJoin arm (D8.geodesic x wy (D6.vertex x w o))).2
        have hW_eq : W = SCShort.bbSeg (D6.vertex x w) j o := by
          by_contra hWne
          have hnonnat : SCShort.IsNonNatArm x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 0 j o arm := by
            refine ⟨ho_ne, hwalk, hnd, hhd, by omega, hne_prev, wy, dy, hlast.trans hwy, hdy, ?_, hWne⟩
            have hsub : arm.length - 1 = y.length + 1 := by omega
            rw [hsub]; simp only [Nat.cast_zero, add_zero]; exact hle
          have hwit : SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R y o :=
            ⟨mem_union_left _ hy_nd, arm, harm_eq, hnonnat⟩
          have hy_sub : y ∈ SCShort.subPos T0 v' := mem_filter.mpr ⟨mem_union_left _ hy_nd, List.take_prefix _ y⟩
          have hterm_nn : ∀ q ∈ SCShort.subPos T0 v', ∀ o' ∈ ({o} : Finset ℕ),
              0 ≤ (if SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R q o' then
                ((1 : ℕ) : ℝ) * (d : ℝ) ^ (-(1 - D8.decay L) * ((q.length - v'.length : ℕ) : ℝ))
              else 0) := by
            intro q _ o' _; split_ifs <;> positivity
          have hsingle : (d : ℝ) ^ (-(1 - D8.decay L) * ((y.length - v'.length : ℕ) : ℝ)) ≤
              ∑ q ∈ SCShort.subPos T0 v', ∑ o' ∈ ({o} : Finset ℕ),
                if SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R q o' then
                  ((1 : ℕ) : ℝ) * (d : ℝ) ^ (-(1 - D8.decay L) * ((q.length - v'.length : ℕ) : ℝ))
                else 0 := by
            have h1 := Finset.single_le_sum (f := fun q => ∑ o' ∈ ({o} : Finset ℕ),
              if SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R q o' then
                ((1 : ℕ) : ℝ) * (d : ℝ) ^ (-(1 - D8.decay L) * ((q.length - v'.length : ℕ) : ℝ))
              else 0) (fun q hq => Finset.sum_nonneg fun o' ho' => hterm_nn q hq o' ho') hy_sub
            simpa [hwit] using h1
          have hW_ge : (d : ℝ) ^ (3 * K.Blast + 3) * (d : ℝ) ^ (-(1 - D8.decay L) * (K.Lblk : ℝ)) ≤
              SCShort.z1W d K.Blast (D8.decay L) T0 {o} (fun _ => 1)
                (SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R) v' := by
            unfold SCShort.z1W
            rw [hv'_diff] at hsingle
            exact mul_le_mul_of_nonneg_left hsingle (by positivity)
          have h4L : 4 * K.Lblk ≤ K.Blast := by
            have : 4 * K.Lblk ≤ Probe2Layout.Blast K.Lblk K.bblk := by unfold Probe2Layout.Blast; omega
            omega
          have hexp : (1 : ℝ) ≤ ((3 * K.Blast + 3 : ℕ) : ℝ) + -(1 - D8.decay L) * (K.Lblk : ℝ) := by
            have hL' : (1 : ℝ) ≤ (K.Lblk : ℝ) := by exact_mod_cast hL
            have hB' : 4 * (K.Lblk : ℝ) ≤ (K.Blast : ℝ) := by exact_mod_cast h4L
            push_cast; nlinarith [hdec.1, hdec.2]
          have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
          have hpow : (2 : ℝ) ≤ (d : ℝ) ^ (3 * K.Blast + 3) * (d : ℝ) ^ (-(1 - D8.decay L) * (K.Lblk : ℝ)) := by
            rw [← Real.rpow_natCast (d : ℝ) (3 * K.Blast + 3), ← Real.rpow_add hdpos]
            calc (2 : ℝ) ≤ (d : ℝ) := hd2
              _ = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (d : ℝ) ^ (((3 * K.Blast + 3 : ℕ) : ℝ) + -(1 - D8.decay L) * (K.Lblk : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
          have hlt_v' := hW_lt v' hv'_reg
          have hθ1 : θ v' ≤ 1 := (hTh v').2
          linarith
        -- `jc ≤ dy ≤ δ * (y.length + 1) < y.length + 1`, so `W[1]? = arm[1]?`!
        have hklen_sub : (D8.geodesic x wy (D6.vertex x w o)).length - 1 = dy := by
          rw [hdy] at hklen_ed; exact_mod_cast hklen_ed
        have hjc_le_dy : jc ≤ dy := by
          have := hcj.2.1; omega
        have hjc_lt : jc < y.length + 1 := by
          have h1 : (1 : ℝ) ≤ ((y.length + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos y.length)
          have h2 : (jc : ℝ) ≤ (dy : ℝ) := by exact_mod_cast hjc_le_dy
          have h3 : K.deltaZ1 * ((y.length + 1 : ℕ) : ℝ) < ((y.length + 1 : ℕ) : ℝ) := by nlinarith
          exact_mod_cast (show (jc : ℝ) < ((y.length + 1 : ℕ) : ℝ) by linarith)
        have hW1 : W[1]? = arm[1]? := hcj.2.2.2.2.2.2.1 1 (by omega)
        have hbb1 : (SCShort.bbSeg (D6.vertex x w) j o)[1]? = some (D6.vertex x w (j - 1)) := by
          unfold SCShort.bbSeg
          rw [if_neg (by omega : ¬ j ≤ o)]
          simp only [List.getElem?_map, List.getElem?_range (by omega : 1 < j - o + 1), Option.map_some]
        rw [hW_eq, hbb1] at hW1
        exact hne_prev (by omega) hW1.symm
      rw [hsub_cast] at htri'
      have hdiff_r : ((s.length : ℝ) - (y.length : ℝ)) ≤ (K.Blast + 1 : ℝ) := by
        have : (s.length - y.length : ℕ) ≤ K.Blast + 1 := hdiff_le
        have h' : ((s.length - y.length : ℕ) : ℝ) ≤ (K.Blast + 1 : ℝ) := by exact_mod_cast this
        linarith
      have h1 : K.deltaZ1 * ((s.length : ℝ) - (y.length : ℝ)) ≤ K.deltaZ1 * (K.Blast + 1 : ℝ) :=
        mul_le_mul_of_nonneg_left hdiff_r hδ0
      push_cast at hSL ⊢
      nlinarith
  have haff : K.deltaZ1 * ((s.length + 1 : ℕ) : ℝ) ≤ (m_arm : ℝ) + (K.Dc : ℝ) + K.CZ := by
    have hcz : ProbeG9.CZ K.deltaZ1 (K.Blast + 1) = K.CZ := rfl
    rw [hcz] at hdist_ineq
    exact ProbeG9.g9_affine hdist_ineq (by exact_mod_cast hds_le)
  exact K.g9_slope hK haff

end G9Back

end CritFPTAS.CA1V2J.P7K.S1.G9agy
end
