import CritFPTAS.CA1V2_P7K_S6_g_5
import CritFPTAS.CA1V2_P7K_S6_b
import CritFPTAS.CA1V2_P7K_S3w_Struct

/-! Observable restrictions and stretch links. Adapted from CA1V2_P7_alt_agy_Step6g_GenL.lean:42–534 and CA1V2_P7_Blockers.lean:393. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G.CX

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7K P7K.S6
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option pp.maxSteps 1600
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


open P7.altAgy (wallSlice4_of_block nonwall_obs_disjoint group_nonempty_of_residual)
section GenLInvariants

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)

/-- Every label-level wired tuple of a residual grouping is nonempty and satisfies `obsRest`. -/
theorem obsRest_of_genL (hx : OK (L₀).K ε p x)
    {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group (L₀).block.g r r.work [])
    {WL : List (D4.Frame d x.t)}
    (hgen : MP.GenL p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)) WL) :
    MP.place L₀ x w WL ≠ [] ∧
      ∀ P ∈ MP.place L₀ x w WL, S6.obsRest L₀ x w P.recd := by
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hfin : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  obtain ⟨fs, hfs, hW, -⟩ := hgen
  have hne_bs : bs ≠ [] := group_nonempty_of_residual L₀ p x w hd hR hg hr hbs
  have hlen1 : bs.length = fs.length := by simpa using hfs.length_eq
  have hlen2 : fs.length = WL.length := hW.length_eq
  have hne_pl : MP.place L₀ x w WL ≠ [] := by
    intro h0
    have hl0 : WL.length = 0 := by
      have := congrArg List.length h0; simpa [MP.place] using this
    exact hne_bs (List.eq_nil_of_length_eq_zero (by omega))
  refine ⟨hne_pl, fun P hP => ?_⟩
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hP
  obtain ⟨F, hF, hFG⟩ := S6.forall₂_mem_right hW hG
  rw [List.forall₂_map_left_iff] at hfs
  obtain ⟨B, hB, hBF⟩ := S6.forall₂_mem_right hfs hF
  obtain ⟨s, -, front, -, back, hb, rfl⟩ := (MP.mem_framesL p x w).mp hBF
  obtain ⟨qs, -, rfl⟩ := (MP.mem_wirePre x).mp hFG
  set h_res := D4.restrictTo (L₀).block.g p.R r B
  set I0 := D4.skeleton p.R h_res s
  set P_recd := (D4.emit L₀ x w (D4.matrix WL)
    { hist := h_res, recd := D4.project (D4.project I0 (front ++ back)).base qs }).recd
  have hterm_eq : D4.terminal h_res = B.terminal := S3w.restrict_terminal (L₀).block.g p.R r B
  have hstr_eq : D4.stretch h_res = B.stretch := S3w.restrict_stretch (L₀).block.g p.R r B
  have hbase_str : P_recd.base.str = B.stretch.map WWord.toRec := by
    change I0.str = _; simp [I0, D4.skeleton, hstr_eq]
  have hbase_tk : P_recd.base.tkind = D4.kind B.terminal := by
    change I0.tkind = _; simp [I0, D4.skeleton, hterm_eq]
  have hbase_term : P_recd.base.term = D4.termRec p.R h_res.src B.terminal := by
    change I0.term = _; simp [I0, D4.skeleton, hterm_eq]
  have hbase_first : P_recd.base.first = B.span.1 := by
    unfold IRec.first D4.Block.span
    rw [hbase_str, hbase_term]
    cases hst : B.stretch with
    | nil =>
      simp only [List.map_nil, List.head?_nil, Option.map_none, Option.getD_none]
      cases B.terminal <;> rfl
    | cons v vs => simp [WWord.toRec]
  have hbase_last : P_recd.base.last = B.span.2 := by
    unfold IRec.last D4.Block.span
    rw [hbase_term]
    cases B.terminal <;> rfl
  unfold S6.obsRest
  cases hbt : B.terminal with
  | ob f e att =>
    have htk : P_recd.base.tkind = .wall := by rw [hbase_tk, hbt]; rfl
    rw [if_pos htk]
    exact wallSlice4_of_block L₀ p x w hd hR hg hfin hbs hB hbt hbase_first
      (by rw [hbase_term, hbt]; rfl) (by rw [hbase_term, hbt]; rfl) hbase_str
  | wd u =>
    have htk : P_recd.base.tkind ≠ .wall := by
      rw [hbase_tk, hbt]
      unfold terminalRowsL at hb
      rw [S3w.restrict_terminal, hbt] at hb
      cases hst : u.st <;> simp [D4.kind, kindOf, hst] at hb ⊢
    rw [if_neg htk]
    exact nonwall_obs_disjoint L₀ p x w hR hg hfin hbs hB hbt hbase_first hbase_last

theorem swl_iff_genL (hx : OK (L₀).K ε p x)
    {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group (L₀).block.g r r.work [])
    {WL : List (D4.Frame d x.t)} :
    WL ∈ MP.SWL L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)) ↔
      MP.GenL p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)) WL := by
  rw [MP.mem_SWL]
  exact ⟨fun h1 => h1.1, fun hgen => ⟨hgen, obsRest_of_genL hd Q ε h p x w hx hr hbs hgen⟩⟩

/-- All marks of a label-level placement equal the declared marks of the grouping. -/
theorem allMarks_of_genL (hx : OK (L₀).K ε p x)
    {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group (L₀).block.g r r.work [])
    {WL : List (D4.Frame d x.t)}
    (hgen : MP.GenL p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)) WL) :
    P7.Stretch.allMarks (permanents x.P w) (MP.place L₀ x w WL) =
      P7.Stretch.declared (permanents x.P w) (bs.flatMap D4.Block.work) := by
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨hblk, -⟩ := S3w.residual_blocks hd hR hg hr hbs
  obtain ⟨fs, hfs, hW, -⟩ := hgen
  have hm : (MP.place L₀ x w WL).map (fun u => u.recd.base.marks) =
      bs.map (fun B => insert (D4.mark B.terminal)
        (B.stretch.map (fun v => v.st.cdPiv.getD 0)).toFinset) := by
    rw [List.forall₂_map_left_iff] at hfs
    have hf1 : List.Forall₂ (fun (B : D4.Block d) (F : D4.Frame d x.t) =>
        F.recd.base.marks = insert (D4.mark B.terminal)
          (B.stretch.map (fun v => v.st.cdPiv.getD 0)).toFinset) bs fs :=
      hfs.imp fun B F hF => by
        obtain ⟨s, -, front, -, back, -, rfl⟩ := (MP.mem_framesL p x w).mp hF
        change insert (D4.mark (D4.terminal (D4.restrictTo (L₀).block.g p.R r B)))
          ((D4.stretch (D4.restrictTo (L₀).block.g p.R r B)).map (fun v => v.st.cdPiv.getD 0)).toFinset = _
        rw [S3w.restrict_terminal, S3w.restrict_stretch]
    have hf2 : List.Forall₂ (fun (F G : D4.Frame d x.t) => G.recd.base.marks = F.recd.base.marks) fs WL :=
      hW.imp fun F G hG => by
        obtain ⟨qs, -, rfl⟩ := (MP.mem_wirePre x).mp hG; rfl
    have hf3 : List.Forall₂ (fun (B : D4.Block d) (G : D4.Frame d x.t) =>
        (D4.emit L₀ x w (D4.matrix WL) G).recd.base.marks = insert (D4.mark B.terminal)
          (B.stretch.map (fun v => v.st.cdPiv.getD 0)).toFinset) bs WL :=
      MP.forall₂_trans' (fun _ _ _ h1 h2 => h2.trans h1) hf1 hf2
    unfold MP.place
    rw [List.map_map]
    exact MP.forall₂_map_eq_mem (fun _ _ _ h => h) hf3
  rw [P7.Stretch.allMarks, P7.Stretch.declared, hm]
  congr 1
  have hcl : ∀ B ∈ bs, ∀ v ∈ B.stretch, ∃ j, v.st = .CD j := fun B hB => (hblk B hB).stretchCD
  clear hm hfs hW hbs hblk
  induction bs with
  | nil => simp
  | cons B bs ih =>
    have he : B.stretch.map (fun v => v.st.cdPiv.getD 0) =
        (B.stretch.map Item.wd).map D4.mark := by
      rw [List.map_map]
      refine List.map_congr_left fun v hv => ?_
      obtain ⟨j, hj⟩ := hcl B List.mem_cons_self v hv
      simp [D4.mark, hj, WSt.cdPiv]
    have hh := ih (fun y hy => hcl y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.foldr_cons, hh, he, List.flatMap_cons, D4.Block.work,
      List.map_append, List.toFinset_append, List.map_nil, List.toFinset_cons, List.toFinset_nil]
    ext k
    simp [or_comm]

/-- Exact stretch-link gap identity: for any stretch word `u ∈ b.stretch` (`u.st = .CD k`) of a
block `b ∈ bs` in `D4.group`, `D5.stopGap (D4.skeleton p.R (restrictTo ... b) s) k` equals
`P7.Stretch.following r u - P7.Stretch.vm u`. -/
private theorem group_stretch_linked {g : ℕ} {r : Replay d x.t}
    (hinv : SC.Phi.Inv g r.work) (hbd : ∀ y ∈ r.work, y.hi ≤ x.t)
    {pre xs : List (Item d)} {ws : List (WWord d)}
    (hwork : r.work = pre ++ ws.map Item.wd ++ xs)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group g r xs ws) :
    ∀ b ∈ bs, ∀ (l₁ : List (WWord d)) (u : WWord d) (l₂ : List (WWord d)),
      b.stretch = l₁ ++ u :: l₂ →
      P7.Stretch.following r u = (l₂.head?.map P7.Stretch.vm).getD (D4.mark b.terminal) := by
  have hlink := P7.Stretch.linked r hinv
  induction xs generalizing pre ws bs with
  | nil =>
    rw [D4.group] at hbs; split at hbs <;> simp at hbs
    subst hbs; simp
  | cons y ys ih =>
    cases y with
    | ob lo hi att =>
      rw [D4.group] at hbs
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hbs
      intro b hb l₁ u l₂ hstr
      rcases List.mem_append.mp hb with h1 | h2
      · unfold D4.wallBlocks at h1
        split at h1
        · simp at h1
        · rename_i z zs hz
          rcases List.mem_cons.mp h1 with rfl | h1'
          · dsimp only at hstr
            have hws_ne : ws ≠ [] := by rw [hstr]; simp
            have hne' : (!ws.isEmpty) = true := by cases ws <;> simp at hws_ne ⊢
            have hob_mem : Item.ob lo hi att ∈ r.work := by rw [hwork]; simp
            have hlo_t : lo ≤ x.t := (hinv.lohi _ hob_mem).trans (hbd _ hob_mem)
            obtain ⟨z', zs', hz', hzl⟩ := P7.Stretch.first_wall r g lo hi hlo_t
            rw [hne'] at hz; rw [hz] at hz'; obtain ⟨rfl, rfl⟩ := List.cons.inj hz'
            have hmark : D4.mark (D4.sliceItem att z) = lo := by
              simp [D4.sliceItem, D4.mark, hzl]
            have hsplit : r.work = (pre ++ l₁.map Item.wd) ++ Item.wd u :: (l₂.map Item.wd ++ Item.ob lo hi att :: ys) := by
              rw [hwork, hstr]; simp [List.append_assoc]
            rw [hlink _ u _ hsplit, hmark]
            cases l₂ with
            | nil => simp [P7.Stretch.firstMark, D4.mark]
            | cons v vs => simp [P7.Stretch.firstMark, P7.Stretch.vm]
          · obtain ⟨z', -, rfl⟩ := List.mem_map.mp h1'
            simp at hstr
      · exact ih (pre := pre ++ ws.map Item.wd ++ [Item.ob lo hi att]) (ws := [])
          (by simp [hwork, List.append_assoc]) hl b h2 l₁ u l₂ hstr
    | wd v =>
      rw [D4.group] at hbs
      split at hbs
      · simp at hbs
      have hclose : ∀ bs' ∈ (D4.group g r ys []).map (⟨ws, .wd v⟩ :: ·),
          ∀ b ∈ bs', ∀ l₁ u l₂, b.stretch = l₁ ++ u :: l₂ →
            P7.Stretch.following r u = (l₂.head?.map P7.Stretch.vm).getD (D4.mark b.terminal) := by
        intro bs' hbs' b hb l₁ u l₂ hstr
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hbs'
        rcases List.mem_cons.mp hb with rfl | hb'
        · dsimp only at hstr
          have hsplit : r.work = (pre ++ l₁.map Item.wd) ++ Item.wd u :: (l₂.map Item.wd ++ Item.wd v :: ys) := by
            rw [hwork, hstr]; simp [List.append_assoc]
          rw [hlink _ u _ hsplit]
          cases l₂ with
          | nil => simp [P7.Stretch.firstMark, D4.mark]
          | cons v' vs => simp [P7.Stretch.firstMark, P7.Stretch.vm]
        · exact ih (pre := pre ++ ws.map Item.wd ++ [Item.wd v]) (ws := [])
            (by simp [hwork, List.append_assoc]) hl b hb' l₁ u l₂ hstr
      dsimp only at hbs
      split at hbs
      · rcases List.mem_append.mp hbs with h1 | h2
        · exact hclose bs h1
        · exact ih (pre := pre) (ws := ws ++ [v]) (by simp [hwork, List.append_assoc]) h2
      · exact hclose bs hbs

theorem stopGap_of_genL (hx : OK (L₀).K ε p x)
    {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group (L₀).block.g r r.work [])
    {b : D4.Block d} (hb : b ∈ bs) {u : WWord d} (hu : u ∈ b.stretch)
    {k : ℕ} (hcd : u.st = .CD k) (s : Fin d) :
    D5.stopGap (D4.skeleton p.R (D4.restrictTo (L₀).block.g p.R r b) s) k =
      P7.Stretch.following r u - P7.Stretch.vm u := by
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hfin : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  have hinv := (P3.layer_valid p x L₀ w hR hg hfin).1
  have hbd := P7.Stretch.bounds_layer hR hg hfin
  obtain ⟨hblk, -⟩ := S3w.residual_blocks hd hR hg hr hbs
  have hok := hblk b hb
  obtain ⟨l₁, l₂, hstr⟩ := List.append_of_mem hu
  have hfol := group_stretch_linked x hinv hbd (pre := []) (ws := []) (by simp) hbs b hb l₁ u l₂ hstr
  have hvm_map : ∀ ws : List (WWord d), (∀ v ∈ ws, ∃ j, v.st = .CD j) →
      ws.map (fun v => v.st.cdPiv.getD 0) = ws.map P7.Stretch.vm := by
    intro ws hws
    refine List.map_congr_left fun v hv => ?_
    obtain ⟨j, hj⟩ := hws v hv
    simp [P7.Stretch.vm, D4.mark, hj, WSt.cdPiv]
  set I := D4.skeleton p.R (D4.restrictTo (L₀).block.g p.R r b) s
  have hsp_eq : I.strPiv = b.stretch.map P7.Stretch.vm := by
    change (D4.stretch (D4.restrictTo (L₀).block.g p.R r b)).map (fun v => v.st.cdPiv.getD 0) = _
    rw [S3w.restrict_stretch]
    exact hvm_map b.stretch hok.stretchCD
  have htm_eq : I.tmark = D4.mark b.terminal := by
    change D4.mark (D4.terminal (D4.restrictTo (L₀).block.g p.R r b)) = _
    rw [S3w.restrict_terminal]
  have hnd : I.strPiv.Nodup := MP.strPiv_nodup (L := L₀) (p := p) (x := x) (r := r) hok s
  have hvm_u : P7.Stretch.vm u = k := by simp [P7.Stretch.vm, D4.mark, hcd, WSt.cdPiv]

  rw [hvm_u]
  apply MP.stopGap_link (I := I) hnd (ij := (k, P7.Stretch.following r u))
  rw [hsp_eq, htm_eq, hstr, List.map_append, List.map_cons, hvm_u, hfol]
  have hz (l₁ l₂ : List ℕ) (a tm : ℕ) :
      (a, l₂.head?.getD tm) ∈ (l₁ ++ a :: l₂).zip ((l₁ ++ a :: l₂).tail ++ [tm]) := by
    induction l₁ with
    | nil => cases l₂ <;> simp
    | cons b bs ih =>
      rw [List.cons_append, List.tail_cons]
      have hl : (bs ++ a :: l₂) ++ [tm] = (bs ++ a :: l₂).head (by simp) ::
          ((bs ++ a :: l₂).tail ++ [tm]) := by cases bs <;> rfl
      rw [hl, List.zip_cons_cons]
      exact List.mem_cons_of_mem _ ih
  simpa only [List.head?_map] using hz (l₁.map P7.Stretch.vm) (l₂.map P7.Stretch.vm) k (D4.mark b.terminal)

end GenLInvariants

end CritFPTAS.CA1V2J.P7K.S6.G.CX
