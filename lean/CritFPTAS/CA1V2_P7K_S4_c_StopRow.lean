import CritFPTAS.CA1V2_P7K_S4_c_Stop

/-!
# CA-1 v2, P7K, Step 4 (piece 4c, physical half: stopped scalars of a placement)

A stop row of a part is a row of `D4.stopped L x w (i, j₂)` for a link `(i, j₂)` of the stretch of
its block (`D4.stopMenus`, CA1V2_D4.lean:356): `i` is a stretch pivot, `j₂` the next pivot or the
terminal mark, and its gap is `D5.stopGap = j₂ − i` (CA1V2_D5.lean:79). The pivots of a residual
block increase strictly and precede the terminal mark (`strPiv_sorted`, from `S3w.BlockOK`: the gap
rule and `WWord.StPos`). The stop tree is the forward tree at the departure `v_{i+1}`
(`departure_root`); on it the link reads the spins only on `strSet D₀ v i j₂` and at inactive pins
(`link_inv`, with agy `k4U_spin_local` and `z4U_spin_local`), or, on a pin cut, at `v_{i+1}` alone.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4c
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open ConcreteC (vEnc vDec)
open P7K.S4 (rowValue flipTo Uncov decls PreOf PairCtx)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## Links of a stretch -/

section Links

theorem links_props {tm : ℕ} : ∀ {P : List ℕ}, P.Pairwise (· < ·) → (∀ i ∈ P, i < tm) →
    ∀ ij ∈ P.zip (P.tail ++ [tm]), (∀ h, P.head? = some h → h ≤ ij.1) ∧ ij.1 < ij.2 ∧ ij.2 ≤ tm
  | [], _, _, ij, hij => by simp at hij
  | [a], _, hlt, ij, hij => by
    simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_singleton] at hij
    subst hij
    exact ⟨fun h hh => by simp at hh; omega, hlt a (by simp), le_rfl⟩
  | a :: b :: P, hs, hlt, ij, hij => by
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.mem_cons] at hij
    obtain ⟨hab, hs'⟩ := List.pairwise_cons.mp hs
    rcases hij with rfl | hij
    · exact ⟨fun h hh => by simp at hh; omega, hab b (by simp), (hlt b (by simp)).le⟩
    · have := links_props hs' (fun i hi => hlt i (List.mem_cons_of_mem _ hi)) ij
        (by simpa using hij)
      refine ⟨fun h hh => ?_, this.2⟩
      simp at hh
      subst hh
      have h2 := this.1 b rfl
      have h3 := hab b (by simp)
      omega

theorem find_fst {α : Type} {l : List (ℕ × α)} (hnd : (l.map Prod.fst).Nodup) {ij : ℕ × α}
    (hij : ij ∈ l) : l.find? (fun a => a.1 == ij.1) = some ij := by
  induction l with
  | nil => simp at hij
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases ha : a.1 = ij.1
    · have hai : a = ij := by
        rcases List.mem_cons.mp hij with h | h
        · exact h.symm
        · exact absurd (ha ▸ List.mem_map_of_mem (f := Prod.fst) h) hnd.1
      rw [List.find?_cons_of_pos (by simp [ha]), hai]
    · have hij' : ij ∈ l := by
        rcases List.mem_cons.mp hij with h | h
        · exact absurd (by rw [h]) ha
        · exact h
      rw [List.find?_cons_of_neg (by simpa using ha)]
      exact ih hnd.2 hij'

theorem stopGap_link {I : IRec d} (hs : I.strPiv.Pairwise (· < ·)) {ij : ℕ × ℕ}
    (hij : ij ∈ I.strPiv.zip (I.strPiv.tail ++ [I.tmark])) :
    D5.stopGap I ij.1 = ij.2 - ij.1 := by
  have hlen : I.strPiv.length ≤ (I.strPiv.tail ++ [I.tmark]).length := by simp; omega
  have hfst : (I.strPiv.zip (I.strPiv.tail ++ [I.tmark])).map Prod.fst = I.strPiv :=
    List.map_fst_zip hlen
  have hnd : ((I.strPiv.zip (I.strPiv.tail ++ [I.tmark])).map Prod.fst).Nodup := by
    rw [hfst]
    exact hs.imp (fun h => Nat.ne_of_lt h)
  unfold D5.stopGap
  simp only [find_fst hnd hij, Option.map_some, Option.getD_some]

/-- The pivots of the stretch of a residual block increase strictly and precede its mark. -/
theorem strPiv_sorted {g t : ℕ} {b : D4.Block d} (hb : S3w.BlockOK g t b) :
    (b.stretch.map fun w => w.st.cdPiv.getD 0).Pairwise (· < ·) ∧
      (∀ i ∈ b.stretch.map (fun w => w.st.cdPiv.getD 0), i < D4.mark b.terminal) ∧
      D4.mark b.terminal ≤ t := by
  have hwork : b.work = b.stretch.map Item.wd ++ [b.terminal] := rfl
  have hgap := hb.gap
  rw [hwork, List.pairwise_append] at hgap
  obtain ⟨hgs, -, hgt⟩ := hgap
  have hpiv : ∀ v ∈ b.stretch, v.s ≤ v.st.cdPiv.getD 0 ∧ v.st.cdPiv.getD 0 ≤ v.e := by
    intro v hv
    obtain ⟨i, hi⟩ := hb.stretchCD v hv
    have hpos := (hb.words v (by rw [hwork]; exact List.mem_append_left _ (List.mem_map_of_mem hv))).2
    unfold WWord.StPos at hpos
    rw [hi] at hpos ⊢
    exact hpos
  have hterm : Item.lo b.terminal ≤ D4.mark b.terminal ∧ D4.mark b.terminal ≤ Item.hi b.terminal := by
    have hmem : b.terminal ∈ b.work := by rw [hwork]; simp
    cases ht : b.terminal with
    | ob lo hi att =>
      have := hb.ord _ hmem
      rw [ht] at this
      exact ⟨le_rfl, this⟩
    | wd u =>
      have hpos := (hb.words u (by rw [← ht]; exact hmem)).2
      simp only [D4.mark, Item.lo, Item.hi]
      unfold WWord.StPos at hpos
      cases hst : u.st <;> rw [hst] at hpos <;> simp only [WSt.cdPiv, Option.getD_some, Option.getD_none] <;>
        first | omega | (obtain ⟨h1, h2⟩ := hpos; omega) | skip
      all_goals
        have := hb.ord _ hmem
        rw [ht] at this
        simp only [Item.lo, Item.hi] at this
        omega
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    rw [List.pairwise_map] at hgs
    refine hgs.imp_of_mem fun {v₁ v₂} h1 h2 h12 => ?_
    have := hpiv v₁ h1
    have := hpiv v₂ h2
    simp only [Item.lo, Item.hi] at h12
    omega
  · intro i hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    have h1 := hgt (Item.wd v) (List.mem_map_of_mem hv) b.terminal (by simp)
    have := hpiv v hv
    simp only [Item.hi] at h1
    omega
  · have hmem : b.terminal ∈ b.work := by rw [hwork]; simp
    exact hterm.2.trans (hb.hiT _ hmem)

end Links

/-! ## The stop rows of a part -/

section StopRows
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem stopped_data {ij : D2.Span} {q : D4.Inc d} (hq : q ∈ D4.stopped L x w ij) :
    ∃ hi : ij.1 < x.t, q.1.pos = ij.1 ∧ q.2.nm = none ∧ q.1.ch = .stop ∧
      q.1.slot = some (AH.N.RD8S.slotL (letterAt w ⟨ij.1, hi⟩)).val := by
  unfold D4.stopped at hq
  dsimp only at hq
  split at hq
  · rename_i hi
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    obtain ⟨tm, rh, qr, rfl⟩ := S3w.terms_form ht
    exact ⟨hi, rfl, rfl, rfl, rfl⟩
  · simp at hq

/-- **The structure of a stop row of a part** of a pre-placement of a residual grouping. -/
theorem stop_row (hd : 2 ≤ d) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {r : Replay d x.t}
    (hres : r ∈ P7.residual L p x w) {bs : List (D4.Block d)}
    (hbs : bs ∈ D4.group L.block.g r r.work [])
    {e : List (Part d x.t)} (he : e ∈ decoratePre L p x w (bs.map (D4.restrictTo L.block.g p.R r)))
    {J : Part d x.t} (hJ : J ∈ e) {q : D4.Inc d} (hq : q ∈ D4.rows J.recd) (hc : q.1.ch = .stop) :
    ∃ i₁ rest next, J.recd.base.strPiv = i₁ :: rest ∧ i₁ ≤ q.1.pos ∧ q.1.pos < next ∧
      next ≤ J.recd.base.tmark ∧ J.recd.base.tmark ≤ x.t ∧
      D5.stopGap J.recd.base q.1.pos = next - q.1.pos ∧ q.2.nm = none ∧
      ∃ hpos : q.1.pos < x.t, q.1.slot = some (AH.N.RD8S.slotL (letterAt w ⟨q.1.pos, hpos⟩)).val := by
  obtain ⟨h, hh, F, hF, rs, ms, qs, hqs, rfl⟩ := part_frame L p x w he hJ
  rw [rows_emit_project] at hq
  obtain ⟨s, front, hfront, back, hback, hrows, hFh, hFrec⟩ := frame_rows hF
  obtain ⟨q0, hq0, hsame⟩ := S3w.forall₂_mem (product_forall₂ hqs) hq
  have hc0 : q0.1.ch = .stop := (wired_same hsame).ch ▸ hc
  have hqq : q = q0 := wired_eq_of_ne_mat hsame (by rw [hc0]; intro h; cases h)
  subst hqq
  rw [hrows] at hq0
  have hqf : q ∈ front := (List.mem_append.mp hq0).resolve_right fun hb =>
    back_not_stop hback hb hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh
  obtain ⟨hblk, -⟩ := S3w.residual_blocks hd hR hg hres hbs
  obtain ⟨hsort, hlt, htm⟩ := strPiv_sorted (hblk b hb)
  -- the stretch and mark of the skeleton
  have hstr : (D4.skeleton p.R (D4.restrictTo L.block.g p.R r b) s).strPiv =
      b.stretch.map fun w => w.st.cdPiv.getD 0 := by
    change (D4.stretch (D4.restrictTo L.block.g p.R r b)).map _ = _
    rw [S3w.restrict_stretch]
  have hmk : (D4.skeleton p.R (D4.restrictTo L.block.g p.R r b) s).tmark = D4.mark b.terminal := by
    change D4.mark (D4.terminal (D4.restrictTo L.block.g p.R r b)) = _
    rw [S3w.restrict_terminal]
  obtain ⟨l, hl, hql⟩ := S4.mem_product hfront q hqf
  unfold D4.stopMenus at hl
  obtain ⟨ij, hij, rfl⟩ := List.mem_map.mp hl
  obtain ⟨hi, hpos, hnm, -, hslot⟩ := stopped_data L x w hql
  rw [hstr, hmk] at hij
  obtain ⟨hhead, hlt12, hle2⟩ := links_props hsort hlt ij hij
  have hrec : (D4.emit L x w ms { F with recd := D4.project F.recd.base qs }).recd.base.strPiv =
      b.stretch.map fun w => w.st.cdPiv.getD 0 := by
    change F.recd.base.strPiv = _
    rw [hFrec]
    exact hstr
  have hrecm : (D4.emit L x w ms { F with recd := D4.project F.recd.base qs }).recd.base.tmark =
      D4.mark b.terminal := by
    change F.recd.base.tmark = _
    rw [hFrec]
    exact hmk
  cases hP : b.stretch.map (fun w => w.st.cdPiv.getD 0) with
  | nil => rw [hP] at hij; simp at hij
  | cons i₁ rest =>
    refine ⟨i₁, rest, ij.2, by rw [hrec, hP], ?_, ?_, ?_, ?_, ?_, hnm, ?_⟩
    · rw [hpos]; exact hhead i₁ (by rw [hP]; rfl)
    · rw [hpos]; exact hlt12
    · rw [hrecm]; exact hle2
    · rw [hrecm]; exact htm
    · have hgap := stopGap_link (I := (D4.emit L x w ms { F with recd := D4.project F.recd.base qs }).recd.base)
        (by rw [hrec]; exact hsort) (ij := ij) (by rw [hrec, hrecm]; exact hij)
      rw [hpos]
      exact hgap
    · rw [hpos]
      exact ⟨hi, hslot⟩

end StopRows


/-! ## The link of a stop row -/

section Link
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem slot_form {i : D6.Index d x.t} {pos : ℕ} {s : Fin d} (hphys : D6.physical x w i = some (pos, s))
    (n : ℕ) : D8.slot x w i n = ⟨D6.vertex x w pos, (D8.slot x w i n).c,
      fun k => D8.nextIdx (D8.slot x w i n).c (D6.vertex x w (pos + 2 + k))
        (D8.chain (D8.slot x w i n).c (D6.vertex x w) pos k)⟩ := by
  unfold D8.slot
  simp only [hphys, Option.map_some, Option.getD_some]

/-- The labels of a cut without interior and with at most the root as a leaf. -/
theorem layLab_flat {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {T : SCCutsPre.Cut V (n + 1)}
    (hS : T.S = ∅) (hP : T.P ⊆ {[]}) {γ : SC.Proj.Pos n} {v : V} (h : CompT11.layLab T γ = some v) :
    v = T.lab [] := by
  cases γ with
  | nil =>
    simp only [CompT11.layLab, CompT11.wordOf, Option.map_some, Option.some.injEq] at h
    exact h.symm
  | cons j γ' =>
    exfalso
    have hused : CompT11.usedL T [] = [] := by
      unfold CompT11.usedL
      refine List.filter_eq_nil_iff.mpr fun i _ => ?_
      simp only [List.nil_append, hS, Finset.empty_union, decide_eq_true_eq]
      intro hi
      have := hP hi
      simp at this
    simp [CompT11.layLab, CompT11.wordOf, CompT11.slotOf, hused] at h

theorem cutC_flat (hd : 2 ≤ d) {T : SCCutsPre.Cut x.V d} (hS : T.S = ∅) (hP : T.P ⊆ {[]}) :
    (D8.cutC x.P T).S = ∅ ∧ (D8.cutC x.P T).P ⊆ {[]} ∧ (D8.cutC x.P T).lab [] = T.lab [] := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hc : D8.cutC x.P T = T := by simp [D8.cutC]
  rw [hc]
  exact ⟨hS, hP, rfl⟩

/-- On a degenerate stop tree (`weight = 1` or depth zero) the only label is the departure. -/
theorem stop_flat (hd : 2 ≤ d) (hw : x.P.live w) {q : Fin (x.t + 1) × Fin d} {pos : ℕ}
    (hpos : pos < x.t) (hphys : D6.physical x w (.inr q) = some (pos, AH.N.RD8S.slotL (letterAt w ⟨pos, hpos⟩)))
    {n : ℕ} (hdeg : D6.weight x w (.inr q) (some (pos, AH.N.RD8S.slotL (letterAt w ⟨pos, hpos⟩))) = 1 ∨ n = 0)
    {γ : SC.Proj.Pos (d - 1)} {v : x.V} (h : CompT11.layLab (D8.slot x w (.inr q) n).c γ = some v) :
    v = D6.vertex x w (pos + 1) := by
  have hroot := departure_root x w hw hpos
  have hDc : (D8.slot x w (.inr q) n).c =
      D8.cutC x.P (SCLevels.truncCut (D6.cut x w (.inr q)
        (some (pos, AH.N.RD8S.slotL (letterAt w ⟨pos, hpos⟩)))) n) := by
    simp [D8.slot, hphys]
  have hflat : ∃ T : SCCutsPre.Cut x.V d, (D8.slot x w (.inr q) n).c = D8.cutC x.P T ∧
      T.S = ∅ ∧ T.P ⊆ {[]} ∧ T.lab [] = D6.vertex x w (pos + 1) := by
    refine ⟨_, hDc, ?_⟩
    by_cases hW : D6.weight x w (.inr q) (some (pos, AH.N.RD8S.slotL (letterAt w ⟨pos, hpos⟩))) = 1
    · simp only [D6.cut, hW, ↓reduceIte, hroot, Option.getD_some, D6.pin, SCLevels.truncCut]
      refine ⟨by simp, ?_, by simp⟩
      intro γ hγ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hγ
      rcases hγ with ⟨h, -⟩ | ⟨h, -⟩
      · simp [h]
      · simp at h
    · have hn : n = 0 := hdeg.resolve_left hW
      subst hn
      have hbare := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
      have hadj : x.P.GS.Adj (D6.vertex x w pos) (D6.vertex x w (pos + 1)) := hbare.2.1 pos hpos
      have hfc := P7.altAgy.forward_isCut x hd hadj
      simp only [D6.cut, hW, ↓reduceIte, D6.tree, hroot, SCLevels.truncCut]
      refine ⟨by simp, ?_, hfc.root_lab⟩
      intro γ hγ
      simp only [Finset.mem_union, Finset.mem_filter] at hγ
      rcases hγ with ⟨-, hl⟩ | ⟨-, hl⟩
      · simp [List.eq_nil_of_length_eq_zero (by omega : γ.length = 0)]
      · simp [List.eq_nil_of_length_eq_zero hl]
  obtain ⟨T, hT, hS, hP, hlab⟩ := hflat
  obtain ⟨hS', hP', hlab'⟩ := cutC_flat x hd hS hP
  rw [hT] at h
  have := layLab_flat (n := d - 1) (T := cast (by rw [show d - 1 + 1 = d by omega]) (D8.cutC x.P T))
  rw [← hlab, ← hlab']
  obtain ⟨n', rfl⟩ : ∃ n', d = n' + 1 := ⟨d - 1, by omega⟩
  exact layLab_flat hS' hP' h


theorem false_stops {n : ℕ} :
    (fun q : SC.Proj.Pos n => (fun _ => false) q = true) = fun _ => False := by
  funext q
  simp

/-- **A stopped scalar does not read `σ_y`** when `y` is active and avoids the backbone and the
stretch sets of the link `(pos, next)`. -/
theorem link_inv (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (hb : 2 ≤ (D6.Grid L p x).bblk)
    (hw : x.P.live w)
    {q : Fin (x.t + 1) × Fin d} {pos : ℕ} (hpos : pos < x.t)
    (hphys : D6.physical x w (.inr q) = some (pos, AH.N.RD8S.slotL (letterAt w ⟨pos, hpos⟩)))
    {i₁ next : ℕ} (hi₁ : i₁ ≤ pos) (hnext : pos < next) (hnt : next ≤ x.t)
    {y : x.V} (hv : ∀ k, i₁ ≤ k → k ≤ next → y ≠ D6.vertex x w k)
    (hstr : ∀ k, i₁ ≤ k → k < next →
      y ∉ SC.Cover.strSet x.P.GS ((D6.Grid L p x).Dc - 1) (D6.vertex x w) k (k + 1))
    (η : Ω L p x) (hyσ : y ∉ η.1.1)
    (hact : y ∈ Hid2.act (D7.PS x) (D6.Grid L p x).hProm
      (Hid2.cube (D6.Grid L p x) (D6.hidden x L p).toV2 η.1))
    (hstat : Hid2.statusLaw (D6.Grid L p x).hProm (D6.hidden x L p).toV2.stDart
      (Hid2.cube (D6.Grid L p x) (D6.hidden x L p).toV2 η.1)
      (Hid2.status (D6.Grid L p x) (D6.hidden x L p).toV2 η.1) ≠ 0)
    (n : ℕ) (s : D8.Deform d)
    (hs : ∀ sp v, s = some (sp, v) →
      SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk
        (D8.T0D (D8.slot x w (.inr q) n)) sp) :
    D8.link x (D6.Grid L p x) (D8.slot x w (.inr q) n) s
        (D8.marks x (D8.slot x w (.inr q) n)
          (D8.terminals x (D6.Grid L p x) (D8.slot x w (.inr q) n) s ∪
            D8.terminals x (D6.Grid L p x) (D8.slot x w (.inr q) n) none)
          (D8.status L p x w η (.inr q))) (insert y η.1.1) (next - pos) =
      D8.link x (D6.Grid L p x) (D8.slot x w (.inr q) n) s
        (D8.marks x (D8.slot x w (.inr q) n)
          (D8.terminals x (D6.Grid L p x) (D8.slot x w (.inr q) n) s ∪
            D8.terminals x (D6.Grid L p x) (D8.slot x w (.inr q) n) none)
          (D8.status L p x w η (.inr q))) η.1.1 (next - pos) := by
  set K := D6.Grid L p x with hKdef
  set σ := η.1.1 with hσdef
  have hroot := departure_root x w hw hpos
  have hbare := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
  have hadj : x.P.GS.Adj (D6.vertex x w pos) (D6.vertex x w (pos + 1)) := hbare.2.1 pos hpos
  have hDu : (D8.slot x w (.inr q) n).u = D6.vertex x w pos := by
    rw [slot_form x w hphys n]
  have hdec : decide ((D8.slot x w (.inr q) n).u ∈ insert y σ) =
      decide ((D8.slot x w (.inr q) n).u ∈ σ) := by
    have hne : (D8.slot x w (.inr q) n).u ≠ y := by
      rw [hDu]; exact (hv pos hi₁ (by omega)).symm
    simp [Finset.mem_insert, hne]
  by_cases hdeg : D6.weight x w (.inr q) (some (pos, AH.N.RD8S.slotL (letterAt w ⟨pos, hpos⟩))) = 1 ∨
      n = 0
  · have hsig : D8.sigTD (D8.slot x w (.inr q) n) (insert y σ) = D8.sigTD (D8.slot x w (.inr q) n) σ := by
      funext γ
      refine sigTD_insert x σ fun hl => ?_
      have := stop_flat x w hd hw hpos hphys hdeg hl
      exact hv (pos + 1) (by omega) (by omega) this
    unfold D8.link
    rw [hsig, hdec]
  · push Not at hdeg
    obtain ⟨hW, hn0⟩ := hdeg
    obtain ⟨-, hcut, -, -, hreal⟩ := P7.altAgy.slot_geom x w hd (.inr q) hphys hroot hadj hW
      (Nat.one_le_iff_ne_zero.mpr hn0)
    have hy_not_str : y ∉ SC.Cover.strSet x.P.GS (K.Dc - 1) (D6.vertex x w) pos next := by
      intro hy
      obtain ⟨k, hk1, hk2, hk⟩ := strSet_sub hnext hy
      exact hstr k (by omega) hk2 hk
    obtain ⟨hpre, hpre_adj⟩ := previous_facts x w hw (j := pos) (by omega)
    have hM1 : ∀ γ ∈ D8.terminals x K (D8.slot x w (.inr q) n) s ∪
        D8.terminals x K (D8.slot x w (.inr q) n) none,
        (CompT11.layLab (D8.slot x w (.inr q) n).c γ).isSome := by
      intro γ hγ
      rcases Finset.mem_union.mp hγ with h1 | h1 <;> exact (Finset.mem_filter.mp h1).2
    have hleaf : ∀ e : D8.Deform d, (e = s ∨ e = none) →
        ∀ γ ∈ SC.Proj.leaves (SC.Proj.promAt (D8.layout x K (D8.slot x w (.inr q) n) e)
          (D8.marks x (D8.slot x w (.inr q) n)
            (D8.terminals x K (D8.slot x w (.inr q) n) s ∪ D8.terminals x K (D8.slot x w (.inr q) n) none)
            (D8.status L p x w η (.inr q)))),
        CompT11.layLab (D8.slot x w (.inr q) n).c γ ≠ some y := by
      intro e he γ hγ hl
      have hM2 : D8.terminals x K (D8.slot x w (.inr q) n) e ⊆
          D8.terminals x K (D8.slot x w (.inr q) n) s ∪ D8.terminals x K (D8.slot x w (.inr q) n) none := by
        rcases he with rfl | rfl
        · exact Finset.subset_union_left
        · exact Finset.subset_union_right
      have := leaves_inactive_mk L p x w hphys hpre hpre_adj hcut e
        (Hid2.cube K (D6.hidden x L p).toV2 η.1) (Hid2.status K (D6.hidden x L p).toV2 η.1) hstat y
        (D8.status L p x w η (.inr q)) (fun q' _ hne => absurd rfl hne) _ hM1 hM2 γ hγ y hl
      rcases this with h1 | h1
      · exact h1 hact
      · exact x.P.GS.irrefl h1
    have hKL : 1 ≤ K.Lblk := hK.2.1
    have hDc : K.Lblk + 1 ≤ K.Dc := by
      have h1 := hK.cover
      have h2 : Probe2Layout.Blast K.Lblk K.bblk ≤ K.Blast := hK.2.2.1
      unfold Probe2Layout.Blast at h2
      omega
    have hω : 0 ≤ K.omegaK4 := by
      have hpar := hK.param
      linarith [hpar.pos, hpar.two_le]
    set st := D8.marks x (D8.slot x w (.inr q) n)
      (D8.terminals x K (D8.slot x w (.inr q) n) s ∪ D8.terminals x K (D8.slot x w (.inr q) n) none)
      (D8.status L p x w η (.inr q)) with hst
    set c := (D8.slot x w (.inr q) n).c with hc
    have hform := slot_form x w hphys n
    rw [hDu] at hcut hreal
    have hleaf0 : ∀ γ ∈ SC.Proj.leaves (SC.Proj.promAt (CompT11.layT c) st),
        CompT11.layLab c γ ≠ some y := fun γ hγ => hleaf none (.inr rfl) γ hγ
    cases s with
    | none =>
      have hk := P7.altAgy.k4U_spin_local x w (L0 := K.Lblk) (b0 := K.bblk) (Bbuf := K.Bbuf)
        (Dc := K.Dc) (ω := K.omegaK4) hKL hb hDc hω (le_refl pos) hnext hnt hw hcut hreal
        (sp := fun _ => false) (st := st) (stopRootsOK_false _ _ _) hy_not_str
        (by unfold SC.Proj.actT; rw [shortAt_false]; exact hleaf0) σ
      simp only [false_stops] at hk
      unfold SC.Proj.actT at hk
      rw [shortAt_false, Finset.erase_eq_of_notMem hyσ] at hk
      unfold D8.link
      rw [hform]
      exact congrArg (fun t : ℝ => (t : ℂ)) hk
    | some sv =>
      obtain ⟨sp, v'⟩ := sv
      have hk := z4U_spin_local x w (L0 := K.Lblk) (b0 := K.bblk) (Bbuf := K.Bbuf)
        (Dc := K.Dc) (ω := K.omegaK4) hKL hb hDc hω (le_refl pos) hnext hnt hw hcut hreal
        (sp := sp) (st := st) (by have := hs sp v' rfl; rwa [hform] at this) hy_not_str
        (fun γ hγ => hleaf (some (sp, v')) (.inl rfl) γ hγ) hleaf0 σ v'
      unfold D8.link
      rw [hform]
      exact hk

end Link

end CritFPTAS.CA1V2J.P7K.S4c
end
