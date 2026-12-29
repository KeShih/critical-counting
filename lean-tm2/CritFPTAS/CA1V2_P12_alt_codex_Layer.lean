import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P12_alt_codex_Input
import CritFPTAS.CA1V2_P12_alt_codex_Stage
import CritFPTAS.CA1V2_P12_alt_codex_Sum

/-! # P12. Lift the word bound through D9.layer

Specialization of P23.local_clean and P23.single_layer to the
spin bounds, with the same reconstruction of restricted steps.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12.altCodex
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P3 D3 D2 P23
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {d t g : ℕ} (L : Plan d) (p : Par) (x : Instc d)

private theorem local_bound (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {n : ℕ} {a : Replay d x.t} (ha : a ∈ sentinel L p x n) (hc : Clean a) :
    D4.blockers a = insert 0 (insert x.t ∅) ∧
    ∃ l, D9.layer L p {a with fixed := []} = some l ∧ l.work = a.work ∧ l.frozen = [] ∧
      Good l := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    let b := start L p x ∅ s
    let l : Layer d := ⟨b.work,fun u => D9.spinTable s (u.s,u.e) (keptSides u.st)
      (keptForward u.st),[]⟩
    have hb : D4.blockers b = insert 0 (insert x.t ∅) := blockers_start _ _ _ _
    refine ⟨hb,l,?_,rfl,rfl,?_⟩
    · unfold D9.layer
      have hbb : D4.blockers {start L p x ∅ s with fixed := []} = insert 0 (insert x.t ∅) := hb
      rw [hbb]
      simp [b,start,beginReplay,l]
    · intro v hv
      obtain ⟨z,hz,he⟩ := List.mem_map.mp hv
      unfold item at he
      split at he
      · cases Item.wd.inj he
        rename_i hdis
        let P := insert 0 (insert x.t (∅ : Finset ℕ))
        have hi : Interval L.block.g x.t (support p.R s ∪ P) z := mem_spans.mp hz
        have hp : ∀ i ∈ P, i ≤ x.t := by simp [P]
        have hn := free_degree hs hr (by omega) hp (mem_insert_self ..) hi hdis
        have h0 : z.1 ≠ 0 := fun he =>
          disjoint_left.mp hdis (mem_insert_self ..) (mem_Icc.mpr ⟨he.le,Nat.zero_le _⟩)
        refine ⟨hn,?_⟩
        intro σ hσ
        refine (initial_norm hd hr hs z h0 σ hσ).trans ?_
        change (3:ℝ)^(freeWord p.R s z).deg ≤
          3^(freeWord p.R s z).deg * stagePrice d ^ stages (freeWord p.R s z) * thetaW d ^ 0
        rw [pow_zero,mul_one]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (stagePrice_one d))
      · contradiction
  | succ n ih =>
    have hn := (sentinel_valid L p x hr hg ha).1
    have ht := time_bound L p x hr hg ha
    rw [sentinel_succ] at ha
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,j⟩,hj,rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g b.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      have hi := (sentinel_valid L p x hr hg hb).1
      obtain ⟨hc',v,hv⟩ := clean_advance hg hi hm hn ht hc
      obtain ⟨hbl,l,hl,hw,hf,hval⟩ := ih hb hc'
      refine ⟨hbl,l.applyMove r,?_,?_,?_,?_⟩
      · have h := local_move_self hd L.block.g j (insert 0 (insert x.t ∅)) hm
        unfold D9.layer at hl ⊢
        simp only [advance,List.foldlM_append,List.foldlM_cons,List.foldlM_nil]
        unfold D4.blockers at hl ⊢
        simp only [hl]
        simp [hw]
        exact ⟨r,h,rfl⟩
      · simp only [Layer.applyMove,hv,advance]
      · simp only [Layer.applyMove,hv,hf]
      · rw [← hw] at hm
        exact good_move hd hval hm hv
    · rw [List.mem_singleton.mp h] at hc ⊢
      exact ih hb hc


private theorem single_bound (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} (ha : a ∈ finals L p x ∅) (hc : Clean a)
    (hcov : ∀ i ∈ support p.R a.src, ∃ u ∈ words a.work, i ∈ Icc u.s u.e)
    (b : D4.Block d) (hin : ∀ u ∈ words a.work, b.span.1 ≤ u.s ∧ u.e ≤ b.span.2) :
    ∃ l, D9.layer L p (D4.restrictTo L.block.g p.R a b) = some l ∧
      l.frozen = [] ∧ ∀ v ∈ words a.work, 1 ≤ v.deg ∧ Bounded (l.free v) (capWord v) := by
  change a ∈ sentinel L p x (rounds L p x ∅) at ha
  have site (i : ℕ) (hi : ∃ u ∈ words a.work, i ∈ Icc u.s u.e) : D4.inside b.span i := by
    obtain ⟨u,hu,h⟩ := hi
    obtain ⟨hl,hr⟩ := hin _ hu
    exact decide_eq_true ⟨hl.trans (mem_Icc.mp h).1,(mem_Icc.mp h).2.trans hr⟩
  have hs := restrict_all (sentinel_reach L p x ha).1 (R := p.R)
    (fun i hi => site _ (hcov _ hi))
  obtain ⟨hstep,hfix⟩ := clean_steps hd L p x hr hg ha hc
  obtain ⟨hbl,l,hl,hw,hf,hv⟩ := local_bound L p x hd hr hg ha hc
  refine ⟨l,?_,hf,?_⟩
  · let r := D4.restrictTo L.block.g p.R a b
    have hP : insert 0 (insert x.t (D4.blockers r)) =
        insert 0 (insert x.t (D4.blockers {a with fixed := []})) := by
      change insert 0 (insert x.t (D4.blockers (D4.restrictTo _ _ _ _))) =
        insert 0 (insert x.t (D4.blockers a))
      rw [blockers_restrict,hbl]
      ext i
      simp
      tauto
    have hstep' : r.steps = a.steps :=
      List.filter_eq_self.mpr (fun e he => site _ (hstep _ he))
    have hfix' : r.fixed = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      obtain ⟨hz,hz'⟩ := List.mem_filter.mp hz
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at hz'
      exact hz'.2 (hs.symm ▸ hfix _ hz)
    have hsrc : r.src = a.src := hs
    change D9.layer L p r = _
    unfold D9.layer at hl ⊢
    simp only [hsrc, hfix', hstep',beginReplay,hP]
    exact hl
  · intro v h
    apply hv
    rw [hw]
    obtain ⟨y,hy,hy'⟩ := List.mem_filterMap.mp h
    cases y <;> simp at hy'
    exact hy' ▸ hy

private theorem gap_pairs {ys : List (Item d)}
    (hp : ys.Pairwise (fun a b => a.hi + g < b.lo)) :
    (words ys).Pairwise (fun a b => a.e < b.s) := by
  induction ys with
  | nil => simp [words]
  | cons y ys ih =>
    obtain ⟨hf,ht⟩ := List.pairwise_cons.mp hp
    cases y with
    | ob => exact ih ht
    | wd u =>
      refine List.pairwise_cons.mpr ⟨?_,ih ht⟩
      intro v hv
      obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp hv
      cases z <;> simp at hz'
      subst v
      exact lt_of_le_of_lt (Nat.le_add_right ..) (hf _ hz)


private theorem extent {ys : List (Item d)} (hi : Inv g ys)
    {b : D4.Block d} {v : WWord d} (hv : b.terminal = .wd v)
    (he : words ys = b.stretch ++ [v]) :
    b.span.1 ≤ v.e ∧ ∀ u ∈ words ys, b.span.1 ≤ u.s ∧ u.e ≤ b.span.2 := by
  have hp := gap_pairs (P3.Barrier.all_gaps hi.gap hi.lohi)
  rw [he] at hp
  have ho : ∀ u ∈ b.stretch ++ [v], u.s ≤ u.e := by
    rw [← he]
    intro u hu
    obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp hu
    cases z <;> simp at hz'
    subst u
    exact hi.lohi _ hz
  have hl : ∀ u ∈ b.stretch ++ [v], b.span.1 ≤ u.s := by
    unfold D4.Block.span
    rw [hv]
    cases hx : b.stretch with
    | nil => simp [Item.lo]
    | cons z zs =>
      rw [hx,List.cons_append] at hp ho
      intro u hu
      change z.s ≤ u.s
      rcases List.mem_cons.mp hu with rfl|h
      · exact le_rfl
      · exact (ho z List.mem_cons_self).trans ((List.pairwise_cons.mp hp).1 u h).le
  have hs := ho v (by simp)
  refine ⟨(hl v (by simp)).trans hs,?_⟩
  rw [he]
  intro u hu
  refine ⟨hl _ hu,?_⟩
  rw [D4.Block.span,hv]
  change u.e ≤ v.e
  rcases List.mem_append.mp hu with h|h
  · exact ((List.pairwise_append.mp hp).2.2 _ h _ List.mem_cons_self).le.trans hs
  · rw [List.mem_singleton.mp h]

private theorem eval_list (hd : 2 ≤ d) (l : Layer d) (us : List (WWord d))
    (h : ∀ u ∈ us, Bounded (l.free u) (capWord u)) {σ : Spins d} (hσ : UnitSpins σ) :
    |(us.map fun u => l.free u σ).prod| ≤
      scale d (us.map (·.deg)).sum (us.map stages).sum (us.map (·.l)).sum := by
  induction us with
  | nil => simp [scale]
  | cons u us ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,abs_mul]
    refine (mul_le_mul (h _ List.mem_cons_self _ hσ)
      (ih fun v hv => h v (List.mem_cons_of_mem _ hv)) (abs_nonneg _)
      (scale_nn hd _ _ _)).trans ?_
    unfold capWord scale
    simp only [pow_add]
    exact le_of_eq (by ring)

private theorem stretch_stages (us : List (WWord d))
    (hs : ∀ u ∈ us, u.st.cdPiv.isSome) (hn : ∀ u ∈ us, 1 ≤ u.deg) :
    (us.map stages).sum + 2*us.length = 2*(us.map (·.deg)).sum := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have h0 := ih (fun v hv => hs _ (List.mem_cons_of_mem _ hv))
      (fun v hv => hn _ (List.mem_cons_of_mem _ hv))
    have hc : stages u = 2*(u.deg-1) := by simp [stages,hs _ List.mem_cons_self]
    have := hn _ List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,hc]
    omega

private theorem slot_le (w : Word d x.t) (dir : Bool) (I : Part d x.t) :
    slotFraction x w dir I ≤ 1 := by
  classical
  unfold slotFraction
  split
  · exact le_rfl
  · refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast card_le_univ _

open P21.Path
theorem replay_cap (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (w : Word d x.t) (η : Ω L p x)
    {a : Replay d x.t} (ha : a ∈ finals L p x ∅)
    {n : Name L p x} {I : Part d x.t} {z : Profile d} {k l G : ℕ}
    (hc : [I] ∈ split L p x a) (hf : D9.fits L p x n I) (hp : FitsProfile I z)
    (hshape : CA1V2J.shape L p x n = (k,l,G)) (ht : L.block.g+1 < x.t) :
    L.block.g ≤ (iv L p x n).len ∧ I.hist.src.centered.card ≤ k ∧
      ‖D9.replay L p x w η (iv L p x n).cls I‖ ≤ scale d k (2*(k-(z.1+1))+1) l := by
  classical
  obtain ⟨B,v,hB,hv,hist,hw⟩ := one_part hd hr hg ha hc hf
  have hin := (sentinel_valid L p x (n:=rounds L p x ∅) hr hg ha).1
  obtain ⟨hbeg,hi⟩ := extent hin hv hw
  obtain ⟨_,hcd,hcl,hcov⟩ := single_free hd L p x hr hg ha hB hv
  obtain ⟨u,hu,hdsc⟩ := hp.1
  have hev : D4.terminal I.hist = .wd v := by
    rw [hist]
    change (B.stretch.map Item.wd ++ [B.terminal]).getLast?.getD _ = _
    simpa using hv
  cases Item.wd.inj (hev.symm.trans hu)
  have hstr : D4.stretch I.hist = B.stretch := by
    rw [hist]
    change words (B.stretch.map Item.wd ++ [B.terminal]).dropLast = _
    rw [List.dropLast_concat]
    simp [words,List.filterMap_map]
  have hk := hf.1
  simp only [IRec.implicitShape,Bool.and_eq_true,decide_eq_true_eq] at hk
  obtain ⟨r,hr',_,hs,hm,_⟩ := split_marks hc List.mem_cons_self hk.1.1.1
  cases Item.wd.inj (hev.symm.trans hr')
  rw [hstr] at hs hdsc
  have hn := congrArg List.length hdsc
  simp only [List.length_ofFn,List.length_map,List.length_cons,Nat.add_right_cancel_iff] at hn
  have hh := hshape
  unfold CA1V2J.shape at hh
  rw [← hf.2.2.1] at hh
  have hdeg : I.recd.base.kDeg = k := (Prod.mk.inj hh).1
  have hlen : I.recd.base.lCont = l := (Prod.mk.inj (Prod.mk.inj hh).2).1
  rw [IRec.kDeg,hs,hm] at hdeg
  rw [IRec.lCont,hs,hm] at hlen
  simp only [List.map_map,Function.comp_def] at hdeg hlen
  refine ⟨?_,?_,?_⟩
  · obtain ⟨_,hlen',_,_⟩ := D9.iv_data L p x n
    rw [← hf.2.2.1] at hlen'
    change (iv L p x n).len =
      I.recd.base.last + L.block.g - 1 + 1 - I.recd.base.padStart at hlen'
    have hfirst : I.recd.base.first = B.span.1 := by
      rw [IRec.first,hs,hm,D4.Block.span,hv]
      cases B.stretch <;> rfl
    rw [IRec.padStart,hfirst,IRec.last,hm] at hlen'
    omega
  · have hle : I.hist.src.centered.card ≤ a.src.centered.card := by
      rw [hist]
      exact card_filter_le _ _
    refine hle.trans ?_
    rw [finals_eq] at ha
    obtain ⟨i,hiIdx,rfl⟩ := List.mem_map.mp ha
    have hhit : Hit L p x (iv L p x n) k l G z i := ⟨hiIdx,I,n,hc,hf,hp,rfl,hshape⟩
    obtain ⟨hwin,hsz,_⟩ := hhit.bounds hd hr hg ht
    rw [src_at,← hsz]
    exact center_count (by omega) ht (path_of_index L p x hiIdx).1 hwin
  · obtain ⟨layer,hl,hfr,hval⟩ := single_bound L p x hd hr hg ha hcl hcov B hi
    rw [hw] at hval
    rw [← hist] at hl
    refine (replay_le L p x w η _ I (scale_nn hd _ _ _) ?_).trans
      (mul_le_of_le_one_right (scale_nn hd _ _ _) (slot_le x w _ _))
    intro c h
    cases Option.some.inj (h.symm.trans hl)
    intro σ hσ
    have heq : words I.hist.work = B.stretch ++ [v] := by
      rw [hist]
      change words (B.stretch.map Item.wd ++ [B.terminal]) = _
      simp [hv,words,List.filterMap_map]
    rw [D9.evaluate,heq,hfr,List.map_nil,List.prod_nil,mul_one]
    refine (eval_list hd _ _ (fun u hu => (hval u hu).2) hσ).trans ?_
    simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,hdeg,hlen]
    have hst := stretch_stages _ hcd (fun u hu => (hval u (List.mem_append_left _ hu)).1)
    have hlast : stages v ≤ 2*(v.deg-1)+1 := by unfold stages; split <;> omega
    have := (hval v (by simp)).1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (stagePrice_one d) (by omega)) (by positivity)) (pow_nonneg (thetaW_pos hd).le _)

end CritFPTAS.CA1V2J.P12.altCodex
end
