import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7K_S6_g_I
import CritFPTAS.CA1V2_P7K_S6_g_5
import CritFPTAS.CA1V2_P7_alt_agy_R_Pure
import CritFPTAS.CA1V2_P7_alt_agy_Disint

/-!
# Step 6g1. Conditional averaging of the label rows

The original independent set stays fixed. We use the pure evaluation of a row on
the support of the sample law. Each occurrence reads a different slot of the status
table. Copying this slot to every other slot realizes the sample in `rowAvg`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open P7.Regularity (BM)
open P7.R.altAgy (atSlotL_fields preL_row_geom pureVal pureVal_bm z4Val_eq_pureVal
  condE_z4Val_eq_pure pmOf mkSample)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace DisintCx
variable {d m : ℕ}

/-! ## No two occurrences have the same position and slot -/

open private P4.piece_bounds from CritFPTAS.CA1V2_P4

section Slots
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

def key (q : D4.Inc d) := (q.1.pos, q.1.slot)

theorem side_pos {r : Replay d x.t} {v : WWord d} {ro : Role} {a : Side d} {q : D4.Inc d}
    (hq : q ∈ sideMenuL x w r v ro a) : q.1.pos = a.piv := by
  unfold sideMenuL at hq
  split at hq
  · obtain ⟨_, _, hq⟩ := List.mem_flatMap.mp hq
    exact (atSlotL_fields x hq).1
  · simp at hq

/-- The pair test separates the two sides even when their pivots coincide. -/
theorem back_keys {r : Replay d x.t} {b : D4.Block d}
    (hb : S3w.BlockOK L.block.g x.t b) {s : Fin d} {back : List (D4.Inc d)}
    (hback : back ∈ terminalRowsL x w (D4.restrictTo L.block.g p.R r b) s) :
    (back.map key).Nodup ∧ ∀ k ∈ back.map key, b.terminal.lo ≤ k.1 ∧ k.1 ≤ b.terminal.hi := by
  unfold terminalRowsL at hback
  rw [S3w.restrict_terminal] at hback
  cases ht : b.terminal with
  | ob a z att =>
    rw [ht] at hback
    simp only [List.mem_singleton] at hback
    subst back
    simp
  | wd v =>
    have hv := (hb.words v (by simp [D4.Block.work, ht])).2
    unfold WWord.StPos at hv
    rw [ht] at hback
    dsimp only at hback
    cases hst : v.st with
    | CD i =>
      rw [hst] at hv hback
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hback
      simpa [Item.lo, Item.hi, key, (atSlotL_fields x hq).1] using hv
    | CP a =>
      rw [hst] at hv hback
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hback
      simpa [Item.lo, Item.hi, key, side_pos x w hq] using hv
    | CO a c =>
      rw [hst] at hv hback
      obtain ⟨q, hq, hm⟩ := List.mem_flatMap.mp hback
      obtain ⟨y, hy, hi⟩ := List.mem_filterMap.mp hm
      split at hi
      · rename_i hpair
        cases hi
        have hq' := side_pos x w hq
        have hy' := side_pos x w hy
        have hne : key q ≠ key y := by
          intro he
          obtain ⟨hp, hs⟩ := Prod.mk.inj he
          have hpc := hq'.symm.trans (hp.trans hy')
          exact hv.1 (G.side_ext hpc ((hpair.1 hpc).mpr hs))
        refine ⟨by simp [hne], ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl)
        · simp only [key, hq', Item.lo, Item.hi]; exact ⟨hv.2.1, hv.2.2.1⟩
        · simp only [key, hy', Item.lo, Item.hi]; exact hv.2.2.2
      · cases hi
    | U1 _ | U2 _ _ | U3 _ _ => rw [hst] at hback; simp at hback

def frameKeys (F : D4.Frame d x.t) := (D4.rows F.recd).map key

theorem frame_keys {r : Replay d x.t} {b : D4.Block d} (hb : S3w.BlockOK L.block.g x.t b)
    {F : D4.Frame d x.t} (hF : F ∈ framesL p x w (D4.restrictTo L.block.g p.R r b)) :
    (frameKeys x F).Nodup ∧ ∀ k ∈ frameKeys x F, b.span.1 ≤ k.1 ∧ k.1 ≤ b.span.2 := by
  obtain ⟨s, -, front, hf, back, hbk, rfl⟩ := (MP.mem_framesL p x w).mp hF
  let I := D4.skeleton p.R (D4.restrictTo L.block.g p.R r b) s
  have hfpos : (front.map key).map Prod.fst = I.strPiv := by
    rw [List.map_map]
    unfold stopMenusL at hf
    have hf' := forall₂_of_product hf
    refine (forall₂_map_eq (u := Prod.fst) (v := Prod.fst ∘ key) ?_ hf').trans
      (List.map_fst_zip (by simp only [List.length_append, List.length_tail, List.length_singleton]; omega))
    intro ij q hq
    unfold stoppedL at hq
    split at hq
    · rw [List.mem_singleton.mp hq]; rfl
    · simp at hq
  have hbounds : ∀ y ∈ b.work, b.span.1 ≤ y.lo ∧ y.hi ≤ b.span.2 :=
    fun y hy => P4.piece_bounds hb.gap hb.ord hy
  have hbnd := hbounds b.terminal (by simp [D4.Block.work])
  have hfront : ∀ k ∈ front.map key, b.span.1 ≤ k.1 ∧ k.1 < b.terminal.lo := by
    intro k hk
    have hm : k.1 ∈ I.strPiv := hfpos ▸ List.mem_map_of_mem (f := Prod.fst) hk
    have hsp : I.strPiv = b.stretch.map (fun v => v.st.cdPiv.getD 0) := by
      change (D4.stretch _).map _ = _
      rw [S3w.restrict_stretch]
    rw [hsp] at hm
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
    have hvw : Item.wd v ∈ b.work := by simp [D4.Block.work, hv]
    obtain ⟨i, hi⟩ := hb.stretchCD v hv
    have hp := (hb.words v hvw).2
    unfold WWord.StPos at hp
    rw [hi] at hp he
    have hlo : b.span.1 ≤ v.s := (hbounds _ hvw).1
    have hgap : v.e + L.block.g < b.terminal.lo :=
      (List.pairwise_append.mp hb.gap).2.2 (.wd v) (List.mem_map_of_mem hv)
        b.terminal List.mem_cons_self
    change i = k.1 at he
    omega
  obtain ⟨hnd, hback⟩ := back_keys L p x w hb hbk
  simp only [frameKeys, rows_project, List.map_append]
  constructor
  · refine List.nodup_append'.mpr ⟨List.Nodup.of_map Prod.fst ?_, hnd, ?_⟩
    · rw [hfpos]
      exact MP.strPiv_nodup (L := L) (p := p) (x := x) (r := r) hb s
    · intro k hk hk'
      exact ((hfront k hk).2.not_ge (hback k hk').1)
  · intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · have := hfront k hk
      have ho := hb.ord b.terminal (by simp [D4.Block.work])
      omega
    · have := hback k hk
      omega

theorem frames_keys (r : Replay d x.t) {bs : List (D4.Block d)} {fs : List (D4.Frame d x.t)}
    (hf : List.Forall₂ (fun b F => F ∈ framesL p x w (D4.restrictTo L.block.g p.R r b)) bs fs)
    (hb : ∀ b ∈ bs, S3w.BlockOK L.block.g x.t b)
    (hs : bs.Pairwise (fun a b => a.span.2 + L.block.g < b.span.1)) :
    (fs.flatMap (frameKeys x)).Nodup := by
  induction hf with
  | nil => simp
  | @cons b F bs fs hF hf ih =>
    obtain ⟨hsep, hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hnd, hpos⟩ := frame_keys L p x w (hb _ List.mem_cons_self) hF
    have hb' : ∀ b' ∈ bs, S3w.BlockOK L.block.g x.t b' :=
      fun b' h => hb b' (List.mem_cons_of_mem _ h)
    rw [List.flatMap_cons]
    refine List.nodup_append'.mpr ⟨hnd, ih hb' hs, ?_⟩
    intro k hk hk'
    obtain ⟨F', hF', hk'⟩ := List.mem_flatMap.mp hk'
    obtain ⟨b', hbmem, hFmem⟩ := forall₂_mem_right hf hF'
    have hle := (frame_keys L p x w (hb' b' hbmem) hFmem).2 k hk'
    have := hpos k hk
    have := hsep b' hbmem
    omega

/-- Wiring and emission preserve the keys in their original order. -/
theorem ordered_keys (hd : 2 ≤ d) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {r : Replay d x.t} (hr : r ∈ P7.residual L p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g r r.work [])
    {e : List (Part d x.t)} (he : e ∈ preL L p x w (bs.map (D4.restrictTo L.block.g p.R r))) :
    ((P7.ordered x e).map fun a => key a.2).Nodup := by
  obtain ⟨hb, hs⟩ := S3w.residual_blocks hd hR hg hr hbs
  obtain ⟨⟨W, ⟨fs, hf, hw, -⟩, rfl⟩, -, -⟩ := (MP.mem_preL L p x w).mp he
  rw [List.forall₂_map_left_iff] at hf
  rw [List.pairwise_map] at hs
  have hnd := frames_keys L p x w r hf hb hs
  have hmap : W.map (frameKeys x) = fs.map (frameKeys x) := by
    refine forall₂_map_eq ?_ hw
    intro F W hW
    obtain ⟨qs, hqs, rfl⟩ := (MP.mem_wirePre x).mp hW
    simp only [frameKeys, rows_project]
    refine forall₂_map_eq ?_ hqs
    intro q y hy
    obtain ⟨_, _, _, rfl⟩ := MP.arrowsPre_wire hy
    rfl
  have hflat : W.flatMap (frameKeys x) = fs.flatMap (frameKeys x) := by
    rw [List.flatMap_def, List.flatMap_def, hmap]
  rw [← hflat] at hnd
  simp only [P7.ordered, MP.place, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def, rows_emit]
  exact hnd

end Slots

/-! ## The status table in the frozen single-row average -/

section Support
variable (L : Plan d) (p : Par) (x : Instc d)
local notation "X₀" => (Hid3.HidIdx3.toV2 (D6.hidden x L p))
local notation "K₀" => (D6.Grid L p x)

/-- A nonzero weight on the darts gives a supported sample, even though the same
dart may occur at several keys. The redraw can always leave the spins unchanged. -/
theorem etaOf_support (hd : 2 ≤ d) (hK : (K₀).Ok) {σ : Finset x.V}
    (hσ : σ ∈ indepSets x.P.G x.P.S) (pm : D8.Dart x → Bool) (u φ : D8.Dart x → ℝ)
    (hpm : SCCube.statusWt (fun q => (K₀).hProm (u q)) pm ≠ 0) :
    onSupport L p x (etaOf L p x σ pm u φ) := by
  refine ⟨hσ, hσ, ?_, ?_⟩
  · change 0 < Hid2.statusLaw (K₀).hProm (X₀).stDart u (fun k => pm ((X₀).stDart k))
    refine lt_of_le_of_ne (N2.statusLaw_nonneg hK.2.2.2.2.2.2.2.1 _ _ _) (Ne.symm ?_)
    unfold Hid2.statusLaw
    unfold SCCube.statusWt at hpm
    exact Finset.prod_ne_zero_iff.mpr fun k _ =>
      Finset.prod_ne_zero_iff.mp hpm ((X₀).stDart k) (mem_univ _)
  · change 0 < Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) (K₀).hProm u) σ σ
    rw [D7.redrawK_PS, Hid2.redrawK, if_pos ⟨hσ, rfl⟩]
    exact div_pos (N2.gibbsW_pos _ hd _) (Finset.sum_pos (fun τ _ => N2.gibbsW_pos _ hd τ)
      ⟨σ, mem_filter.mpr ⟨hσ, rfl⟩⟩)

end Support

section Row
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
local notation "X₀" => (Hid3.HidIdx3.toV2 (D6.hidden x L p))
local notation "K₀" => (D6.Grid L p x)

theorem key_adj (k : (X₀).St) :
    x.P.G.Adj ((X₀).stDart k).1 ((X₀).stDart k).2 := by
  have hk : k.1 ∈ D6.keys x := k.2
  unfold D6.keys at hk
  exact (mem_filter.mp hk).2.2.2

/-- A row reads the table only at keys bearing its issuing vertex and slot. -/
theorem pure_congr (σ : Finset x.V) (u φ : D8.Dart x → ℝ) (e : List (Part d x.t))
    (a : P7.Entry d) {i : D6.Index d x.t} {j : ℕ} {l : Fin d}
    (hi : D6.index x a.1 a.2 = some i) (hp : D6.physical x w i = some (j, l))
    (s t : (X₀).St → Bool)
    (hst : ∀ k : (X₀).St, k.1.1 = D6.vertex x w j → k.1.2.2.1 = l →
      k.1.2.1 = ((D6.previous x w j).getD x.P.root, D6.vertex x w j) →
      k.1.2.2.2.2 = (D6.hidden x L p).copyD (D6.vertex x w j) l → s k = t k) :
    pureVal L p x w σ s u φ e a = pureVal L p x w σ t u φ e a := by
  have hm : pmOf L p x w s i = pmOf L p x w t i := by
    funext q
    unfold pmOf
    rw [hp]
    simp only [D6.promote, D6.statusOf, Hid3.HidIdx3.stOfD]
    split_ifs
    · exact hst _ rfl rfl rfl rfl
    · rfl
  unfold pureVal
  rw [hi]
  dsimp only
  rw [hm]

/-- The average at one slot can be computed using the frozen sample `etaOf`.
Only tables of nonzero Bernoulli weight require a comparison of row values. -/
theorem pure_avg (hd : 2 ≤ d) (hK : (K₀).Ok) {σ : Finset x.V}
    (hσ : σ ∈ indepSets x.P.G x.P.S) (u φ : D8.Dart x → ℝ) (e : List (Part d x.t))
    (a : P7.Entry d) {i : D6.Index d x.t} {l : Fin d} {y : x.V}
    (hi : D6.index x a.1 a.2 = some i)
    (hp : D6.physical x w i = some (a.2.1.pos, l))
    (hr : D4.slotRoot x w a.2.1.pos l = some y)
    (hrec : recombinable x w i a.2)
    (hg : z4Geom x w i a.2.1.pos l y (P7.R.altAgy.capDet L x w i))
    (halt : a.2.1.alt = none) :
    SCCube.statusAvg (fun k : (X₀).St => (K₀).hProm (u ((X₀).stDart k)))
        (fun s => pureVal L p x w σ s u φ e a) = rowAvg L p x w σ u φ e a := by
  let F := fun pm : D8.Dart x → Bool =>
    pureVal L p x w σ (fun k => pm ((X₀).stDart k)) u φ e a
  have hF : ∀ pm₁ pm₂ : D8.Dart x → Bool,
      (∀ q : D8.Dart x, x.P.G.Adj q.1 q.2 → pm₁ q = pm₂ q) → F pm₁ = F pm₂ := by
    intro pm₁ pm₂ he
    have hst : (fun k : (X₀).St => pm₁ ((X₀).stDart k)) =
        fun k => pm₂ ((X₀).stDart k) := funext fun k => he _ (key_adj L p x k)
    unfold F
    rw [hst]
  refine Eq.trans ?_ (Eq.trans
    (P7.altAgy.statusAvg_slot_eq L p x w a.2.1.pos l hg.2.1 hg.2.2.1 u F hF) ?_)
  · refine congrArg (SCCube.statusAvg _) (funext fun s => ?_)
    unfold F
    refine pure_congr L p x w σ u φ e a hi hp s _ ?_
    intro k hv hl hentry hcopy
    have hs := (P7.altAgy.slotStKey_spec L p x w a.2.1.pos l ((X₀).stDart k)
      hg.2.1 hg.2.2.1 (key_adj L p x k) s).2
    refine Eq.trans (congrArg s ?_) hs.symm
    exact Subtype.ext (Prod.ext hv (Prod.ext hentry
      (Prod.ext hl (Prod.ext rfl hcopy))))
  · unfold rowAvg SCCube.statusAvg
    refine Finset.sum_congr rfl fun pm _ => ?_
    by_cases hpm : SCCube.statusWt (fun q => (K₀).hProm (u q)) pm = 0
    · rw [hpm, Complex.ofReal_zero, zero_mul, zero_mul]
    · refine congrArg (_ * ·) ?_
      exact (z4Val_eq_pureVal L p x w
        (mkSample L p x σ (fun k => pm ((X₀).stDart k)) u φ) e a hi hp hr hrec hg halt
        (etaOf_support L p x hd hK hσ pm u φ hpm)).symm

end Row

/-! ## Independence at fixed cube point and phases -/

section Factor
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "X₀" => (Hid3.HidIdx3.toV2 (D6.hidden x L₀ p))
local notation "K₀" => (D6.Grid L₀ p x)

theorem slot_eq {r : RowD} {s : Fin d} (hs : slotFin r = some s) : r.slot = some s.val := by
  unfold slotFin at hs
  cases he : r.slot with
  | none => simp [he] at hs
  | some v =>
    simp only [he, Option.bind_some] at hs
    split at hs
    · cases hs; rfl
    · contradiction

theorem factor (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group (L₀).block.g r r.work [])
    {e : List (Part d x.t)} (he : e ∈ preL L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)))
    {σ : Finset x.V} (hσ : σ ∈ indepSets x.P.G x.P.S) (u φ : D8.Dart x → ℝ) :
    (∑ s : (X₀).St → Bool, (Hid2.statusLaw (K₀).hProm (X₀).stDart u s : ℂ) *
      ∏ j : P7.Occ x e, pureVal L₀ p x w σ s u φ e ((P7.ordered x e).get j)) =
    ∏ j : P7.Occ x e, rowAvg L₀ p x w σ u φ e ((P7.ordered x e).get j) := by
  classical
  let a := fun j : P7.Occ x e => (P7.ordered x e).get j
  choose i l y hi hp hy hrec hg hlo hlt halt using
    fun j : P7.Occ x e => preL_row_geom hd Q ε h p x hx hw hr hbs he (List.get_mem _ j)
  have hslot (j : P7.Occ x e) : (a j).2.1.slot = some (l j).val := by
    obtain ⟨t, ht, hpt⟩ := hrec j
    have htl : t = l j := (Prod.mk.inj (Option.some.inj (hpt.symm.trans (hp j)))).2
    rw [← htl]
    exact slot_eq ht
  let S : P7.Occ x e → Finset (X₀).St := fun j =>
    univ.filter fun k => k.1.1 = D6.vertex x w (a j).2.1.pos ∧ k.1.2.2.1 = l j
  have hdisj : (↑(univ : Finset (P7.Occ x e)) : Set (P7.Occ x e)).PairwiseDisjoint S := by
    intro j _ j' _ hne
    change Disjoint (S j) (S j')
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨hv, hs⟩ := (mem_filter.mp hk).2
    obtain ⟨hv', hs'⟩ := (mem_filter.mp hk').2
    have hbp := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
    have hpos : (a j).2.1.pos = (a j').2.1.pos :=
      hbp.2.2.1 _ _ (hlt j).le (hlt j').le (hv.symm.trans hv')
    have hkey : key (a j).2 = key (a j').2 := by
      unfold key
      rw [hpos, hslot j, hslot j', hs.symm.trans hs']
    have hn := ordered_keys L₀ p x w hd hx.1 (P7.altAgy.plan_g_ge2 hd Q ε h) hr hbs he
    apply hne
    apply Fin.ext
    apply (hn.getElem_inj_iff (i := j.val) (j := j'.val)
      (hi := by simp) (hj := by simp)).mp
    simp only [List.getElem_map]
    exact hkey
  let f := fun j (s : (X₀).St → Bool) => pureVal L₀ p x w σ s u φ e (a j)
  let π := fun k : (X₀).St => (K₀).hProm (u ((X₀).stDart k))
  have hdep : ∀ j ∈ (univ : Finset (P7.Occ x e)), ∀ s t : (X₀).St → Bool, (∀ k ∈ S j, s k = t k) →
      f j s = f j t := by
    intro j _ s t hst
    exact pure_congr L₀ p x w σ u φ e (a j) (hi j) (hp j) s t fun k hv hl _ _ =>
      hst k (mem_filter.mpr ⟨mem_univ _, hv, hl⟩)
  refine (P7.altAgy.statusLaw_prod_indep π univ S hdisj f hdep).trans ?_
  exact Finset.prod_congr rfl fun j _ =>
    pure_avg L₀ p x w hd (P6.grid hd Q ε h p x).2.1 hσ u φ e (a j)
      (hi j) (hp j) (hy j) (hrec j) (hg j) (halt j)

end Factor

/-! ## Integrating both finite lists -/

/-- Apply Fubini to the sum as well as its terms. This handles repeated groupings
and repeated placements without changing multiplicities. -/
theorem sum_integral₂ {ι α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (T : List ι) (f : ι → α → β → ℂ)
    (hf : ∀ i ∈ T, Integrable (fun z : α × β => f i z.1 z.2) (μ.prod ν)) :
    Integrable (fun z : α × β => (T.map fun i => f i z.1 z.2).sum) (μ.prod ν) ∧
    (T.map fun i => ∫ u, ∫ φ, f i u φ ∂ν ∂μ).sum =
      ∫ u, ∫ φ, (T.map fun i => f i u φ).sum ∂ν ∂μ := by
  obtain ⟨hs, he⟩ := S1.integral_list_sum T (fun i (z : α × β) => f i z.1 z.2) hf
  refine ⟨hs, Eq.trans ?_ (integral_prod _ hs)⟩
  rw [he]
  exact congrArg List.sum (List.map_congr_left fun i hi => (integral_prod _ (hf i hi)).symm)

theorem status_bm (L : Plan d) (p : Par) (x : Instc d) (hK : (D6.Grid L p x).Ok)
    (s : (D6.hidden x L p).toV2.St → Bool) :
    BM (fun z : (D8.Dart x → ℝ) × (D8.Dart x → ℝ) =>
      (Hid2.statusLaw (D6.Grid L p x).hProm (D6.hidden x L p).toV2.stDart z.1 s : ℂ)) := by
  have hh := hK.2.2.2.2.2.2.2.1
  refine ⟨?_, 1, zero_le_one, fun z => ?_⟩
  · apply Measurable.complex_ofReal
    unfold Hid2.statusLaw
    refine Finset.measurable_prod _ fun i _ => ?_
    have hm : Measurable (D6.Grid L p x).hProm := (hK.2.2.2.2.2.2.1 0).continuous.measurable
    split_ifs
    · exact hm.comp ((measurable_pi_apply _).comp measurable_fst)
    · exact measurable_const.sub (hm.comp ((measurable_pi_apply _).comp measurable_fst))
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (N2.statusLaw_nonneg hh _ _ _)]
    exact MP.statusLaw_le_one hh _ _ _

end DisintCx

open DisintCx in
/-- Disintegration of the conditional row product at a fixed independent set. -/
theorem disint_proof_cx {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) : Disint hd Q ε h p x := by
  classical
  intro hx w hw r hr σ hσ js _
  let L := plan hd Q ε h
  let X := (D6.hidden x L p).toV2
  let K := D6.Grid L p x
  let A := D8.Dart x → ℝ
  have hK := (P6.grid hd Q ε h p x).2.1
  have : IsProbabilityMeasure Hid2.unitLaw := N2.unitLaw_prob
  have : IsProbabilityMeasure Hid2.phaseLaw1 := N2.phaseLaw1_prob
  have : IsProbabilityMeasure (Hid2.cubeLaw (V := x.V)) := by unfold Hid2.cubeLaw; infer_instance
  have : IsProbabilityMeasure (Hid2.phaseLaw (V := x.V)) := by unfold Hid2.phaseLaw; infer_instance
  let blocks := D4.group L.block.g r r.work []
  let placements := fun bs : List (D4.Block d) => preL L p x w (bs.map (D4.restrictTo L.block.g p.R r))
  let term := fun (e : List (Part d x.t)) (u φ : A) =>
    if slotsOf x e = js then
      (e.map (P7.cycleSign x)).prod * P7.Matrix.factor L p x (P7.matrixRows x e) *
        (∑ s : X.St → Bool, (Hid2.statusLaw K.hProm X.stDart u s : ℂ) *
          ∏ j : P7.Occ x e, pureVal L p x w σ s u φ e ((P7.ordered x e).get j))
    else 0
  let groupTerm := fun (bs : List (D4.Block d)) (u φ : A) =>
    ((placements bs).map fun e => term e u φ).sum
  have hint (bs) (hbs : bs ∈ blocks) (e) (he : e ∈ placements bs) :
      Integrable (fun z : A × A => term e z.1 z.2) (Hid2.cubeLaw.prod Hid2.phaseLaw) := by
    apply BM.integrable
    unfold term
    by_cases hjs : slotsOf x e = js
    · simp only [if_pos hjs]
      exact (BM.const _).mul (BM.sum univ fun s _ =>
        (status_bm L p x hK s).mul (BM.prod univ fun j _ =>
          pureVal_bm p x w hd Q ε h hx hw hr hbs he (List.get_mem _ j) σ s))
    · simp only [if_neg hjs]
      exact BM.const _
  have hgroups := sum_integral₂ blocks groupTerm fun bs hbs =>
    (sum_integral₂ (placements bs) term (hint bs hbs)).1
  refine Eq.trans ?_ (hgroups.2.trans ?_)
  · unfold Psi
    refine congrArg List.sum (List.map_congr_left fun bs hbs => ?_)
    refine Eq.trans ?_ (sum_integral₂ (placements bs) term (hint bs hbs)).2
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    by_cases hjs : slotsOf x e = js
    · rw [if_pos hjs, condE_z4Val_eq_pure p x w hd Q ε h hx hw hr hbs he hσ]
      simp only [term, if_pos hjs, integral_const_mul]
      rfl
    · simp [term, hjs]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun u =>
      integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_))
    unfold PsiS groupTerm
    refine congrArg List.sum (List.map_congr_left fun bs hbs =>
      congrArg List.sum (List.map_congr_left fun e he => ?_))
    unfold term
    rw [DisintCx.factor hd Q ε h p x hx hw hr hbs he hσ u φ]

end CritFPTAS.CA1V2J.P7K.S6.G
end
