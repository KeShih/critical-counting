import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Geometry
import CritFPTAS.CA1V2_P12_alt_codex_Layer

/-!
# Retaining the continuation rate in an optional placement

Adapted from altAgy.d9_layer_bound and altAgy.placement_table_le. Keep
the W3 factor on all visible words. In particular, a matrix incidence
does not have to form a valid singleton placement for this estimate.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D3 D4 ConcreteCA1.L
open SC.Phi.N.lemmaB_inj_aux P3 P12 P12.altCodex P16 altAgy
open P7.Shuffle P7.Shuffle.Sequence
open private altAgy.wdeg altAgy.frozenProd altAgy.fold_inv altAgy.fixed_spinTable_norm
  altAgy.wdeg_items altAgy.degree_sum altAgy.restrict_mem altAgy.extract_placement
  altAgy.words_tracks altAgy.sub_flatMap altAgy.layer_fixed altAgy.quadrature_nonempty
  from CritFPTAS.CA1V2_P16_alt_agy_Replay
open private P12.altCodex.eval_list from CritFPTAS.CA1V2_P12_alt_codex_Layer

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option autoImplicit false
variable {d m t : ℕ}

def cont (I : Part d t) := ((words I.hist.work).map (·.l)).sum

private lemma stages_le (ws : List (WWord d)) (h : ∀ u ∈ ws, 1 ≤ u.deg) :
    (ws.map stages).sum ≤ 2 * (ws.map (·.deg)).sum := by
  induction ws with
  | nil => simp
  | cons u us ih =>
    have hu := h u List.mem_cons_self
    have ht := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    simp only [List.map_cons,List.sum_cons]
    have : stages u ≤ 2 * u.deg := by unfold stages; split <;> omega
    omega

private theorem layer_cont (hd : 2 ≤ d) (L : Plan d) (p : Par) (hg : 1 ≤ L.block.g) (hr : 1 ≤ p.R)
    (r : Replay d t) (hs : r.src ∈ D2.sources d t)
    (hP : ∀ i ∈ D4.blockers r, i ≤ t) (hfix : r.fixed.Pairwise fun a b => a.2 < b.1)
    {l : Layer d} (hl : D9.layer L p r = some l)
    (hsub : (words r.work).Sublist (words l.work)) {σ : Spins d} (hσ : UnitSpins σ) :
    |D9.evaluate r l σ| ≤ (3 * replayUnit d) ^ degTotal (r.src.degree p.R) *
      thetaW d ^ ((words r.work).map (·.l)).sum := by
  let s := r.src
  let D := degTotal (s.degree p.R)
  let P := insert 0 (insert t (D4.blockers r))
  let b := D2.beginReplay L.block.g p.R (D4.blockers r) s
  let l₀ : Layer d :=
    { work := b.work
      free := fun u => D9.spinTable s (u.s, u.e) (keptSides u.st) (keptForward u.st)
      frozen := r.fixed.map fun z => (z, D9.spinTable s z [] []) }
  have hP' : ∀ i ∈ P, i ≤ t := by
    intro i hi
    simp only [P, mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · exact Nat.zero_le _
    · exact le_rfl
    · exact hP i hi
  have h0 : 0 ∈ P := mem_insert_self _ _
  have hu : ∀ i ∈ D2.support p.R s ∪ P, i ≤ t :=
    fun i hi => (mem_union.mp hi).elim (P3.support_bound hs i) (hP' i)
  have hsep := P3.spans_separated (R := p.R) (s := s) (P := P) hu L.block.g
  have hw0 : l₀.work = (D2.spans L.block.g t (D2.support p.R s ∪ P)).map (D2.item p.R s P) := rfl
  have hgood : Good l₀ := by
    intro v hv
    rw [hw0] at hv
    obtain ⟨z, hz, he⟩ := List.mem_map.mp hv
    unfold D2.item at he
    split at he
    · rename_i hdis
      cases Item.wd.inj he
      have hi := P3.mem_spans.mp hz
      have hn := P3.free_degree hs hr hg hP' h0 hi hdis
      have hz0 : z.1 ≠ 0 := fun h0z =>
        disjoint_left.mp hdis h0 (mem_Icc.mpr ⟨h0z.le, Nat.zero_le _⟩)
      refine ⟨hn, ?_⟩
      intro θ hθ
      refine (P12.altCodex.initial_norm hd hr hs z hz0 θ hθ).trans ?_
      change (3 : ℝ) ^ (D2.freeWord p.R s z).deg ≤
        3 ^ (D2.freeWord p.R s z).deg * stagePrice d ^ stages (D2.freeWord p.R s z) * thetaW d ^ 0
      rw [pow_zero, mul_one]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (stagePrice_one d))
    · cases he
  have hwd : altAgy.wdeg l₀.work ≤ D := by
    rw [hw0]
    refine (altAgy.wdeg_items p.R s P _).trans (altAgy.degree_sum hs _ ?_)
    exact hsep.imp fun h => by omega
  have hfz : ∀ θ, UnitSpins θ → |altAgy.frozenProd l₀ θ| ≤ 3 ^ D * replayUnit d ^ (D - altAgy.wdeg l₀.work) := by
    intro θ hθ
    have hfl : altAgy.frozenProd l₀ θ = (r.fixed.map fun z => D9.spinTable s z [] [] θ).prod := by
      simp [altAgy.frozenProd, l₀, Function.comp_def]
    rw [hfl]
    have hprod : ∀ zs : List D2.Span,
        |(zs.map fun z => D9.spinTable s z [] [] θ).prod| ≤
          3 ^ (zs.map fun z => degTotal (D2.degreeAt p.R s z)).sum := by
      intro zs
      induction zs with
      | nil => simp
      | cons z zs ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, abs_mul, pow_add]
        exact mul_le_mul (altAgy.fixed_spinTable_norm hd hr hs z θ hθ) ih (abs_nonneg _) (by positivity)
    refine (hprod r.fixed).trans ?_
    refine (pow_le_pow_right₀ (by norm_num) (altAgy.degree_sum hs _ hfix)).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (replayUnit_one d))
  have hfold : r.steps.foldlM (fun l s => (D4.localMove L.block.g l.work s).map l.applyMove) l₀ =
      some l := hl
  obtain ⟨hgood', hwd', hfz'⟩ := altAgy.fold_inv hd D (3 ^ D) r.steps l₀ l
    hgood hwd hfz hfold
  have hu1 := replayUnit_one d
  have hu0 := zero_le_one.trans hu1
  have hmem : ∀ u ∈ words r.work, Item.wd u ∈ l.work := by
    intro u hu'
    obtain ⟨y, hy, hyu⟩ := List.mem_filterMap.mp (hsub.subset hu')
    cases y <;> simp at hyu
    exact hyu ▸ hy
  have hsum : ((words r.work).map (·.deg)).sum ≤ altAgy.wdeg l.work :=
    (hsub.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  have hev := P12.altCodex.eval_list hd l (words r.work)
    (fun u hu => (hgood' u (hmem _ hu)).2) hσ
  let c := thetaW d ^ ((words r.work).map (·.l)).sum
  have hcn : 0 ≤ c := pow_nonneg (thetaW_pos hd).le _
  have hb : P12.altCodex.scale d ((words r.work).map (·.deg)).sum
      ((words r.work).map stages).sum ((words r.work).map (·.l)).sum ≤
      replayUnit d ^ altAgy.wdeg l.work * c := by
    unfold P12.altCodex.scale
    refine mul_le_mul_of_nonneg_right ?_ hcn
    refine le_trans ?_ (pow_le_pow_right₀ hu1 hsum)
    rw [replayUnit,mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (stagePrice_one _)
      (stages_le _ fun u hu => (hgood' u (hmem u hu)).1)) (by positivity)
  unfold D9.evaluate
  rw [abs_mul]
  change |((words r.work).map fun u => l.free u σ).prod| * |altAgy.frozenProd l σ| ≤ _
  refine (mul_le_mul (hev.trans hb) (hfz' σ hσ) (abs_nonneg _)
    (mul_nonneg (pow_nonneg hu0 _) hcn)).trans_eq ?_
  rw [mul_right_comm, mul_left_comm (replayUnit d ^ _), ← pow_add,
    show altAgy.wdeg l.work + (D - altAgy.wdeg l.work) = D by omega, ← mul_pow]

theorem placement_table_cont (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (w : Word d x.t) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w) {I : Part d x.t} (hI : I ∈ c)
    (σ : Finset x.V) (β : D3.Beta d x.t) :
    |Outer.table L p x w σ I.hist β| ≤ (3 * replayUnit d) ^ degTotal I.intrinsic *
      thetaW d ^ cont I := by
  unfold cont
  obtain ⟨m0⟩ := altAgy.quadrature_nonempty Q
  let ρ : Fin x.t → Fin m := fun _ => m0
  obtain ⟨a, ha, bs, hbs, B, hB, hh, _, hint⟩ := altAgy.extract_placement hc hI
  obtain ⟨l₁, _, he, _, hblk⟩ := P7.local_replay Q hd L p x _ (D3.draw w ρ) a ha
  have hal := allocate hd hr hg Q ρ ha he hbs
  have hcv := hal.covers_work hd hr hg ha hbs
  have ha' : a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) := ha
  obtain ⟨ys, hy, ht⟩ := follows_induction hd hr hg hal.sorted hB
    (fun s hs hcs => init_tracks hd hr hg hal.sorted hB hs hcs) ha' hcv
  obtain ⟨_, k, _, _, hk, hkw, _⟩ := hy.layers Q (D3.draw w ρ)
  let r := D4.restrictTo L.block.g p.R a B
  have hboth := ReplayScale.layers Q L p r (D3.draw w ρ)
  unfold Outer.table
  rw [hh]
  cases hl : D9.layer L p r with
  | none =>
    rw [abs_zero]
    exact mul_nonneg (pow_nonneg (by linarith [replayUnit_pos d]) _) (pow_nonneg (thetaW_pos hd).le _)
  | some l =>
    rw [hk, hl] at hboth
    have hlw : l.work = ys := hboth.work.symm.trans hkw
    have hs : r.src ∈ D2.sources d x.t := altAgy.restrict_mem hal.source_mem _
    have hP : ∀ i ∈ D4.blockers r, i ≤ x.t := by
      intro i hi
      rw [P7.Shuffle.blockers_restrict, hblk] at hi
      have hi' := (mem_filter.mp hi).1
      simp only [mem_insert] at hi'
      rcases hi' with rfl | rfl | hi'
      · exact Nat.zero_le _
      · exact le_rfl
      · exact P3.perm_bound x w i hi'
    have hfix : r.fixed.Pairwise fun a b => a.2 < b.1 := by
      have hf := altAgy.layer_fixed ha'
      have hu : ∀ i ∈ D2.support p.R a.src ∪ insert 0 (insert x.t ∅), i ≤ x.t := by
        intro i hi
        rcases mem_union.mp hi with hi | hi
        · exact P3.support_bound hal.source_mem i hi
        · simp only [mem_insert] at hi
          rcases hi with rfl | rfl | hi
          · exact Nat.zero_le _
          · exact le_rfl
          · simp at hi
      have hsep := P3.spans_separated hu L.block.g
      have heq : D2.support p.R a.src ∪ insert 0 (insert x.t ∅) =
          insert 0 (insert x.t (D2.support p.R a.src)) := by
        ext i; simp only [mem_union, mem_insert, Finset.notMem_empty, or_false]; tauto
      rw [heq] at hsep
      have h1 : r.fixed.Sublist a.fixed := List.filter_sublist
      rw [hf] at h1
      exact (hsep.sublist (h1.trans List.filter_sublist)).imp fun h => by omega
    have hsub : (words r.work).Sublist (words l.work) := by
      rw [hlw, altAgy.words_tracks ht]
      have hw1 : (words B.work).Sublist (words a.work) := by
        rw [← hal.full, ← hal.free]
        exact (altAgy.sub_flatMap Block.work hB).filterMap _
      have hin : ∀ u ∈ words B.work, D4.inside B.span u.s = true := by
        intro u hu
        obtain ⟨y, hy, hyu⟩ := List.mem_filterMap.mp hu
        cases y <;> simp at hyu
        subst hyu
        obtain ⟨h1, h2⟩ := hal.inside B hB _ hy
        have hlo := hal.inv.lohi _ (by
          rw [hal.full]
          obtain ⟨z, hz, hzu⟩ := List.mem_filterMap.mp (hw1.subset hu)
          cases z <;> simp at hzu
          exact hzu ▸ hz)
        simp only [Item.lo, Item.hi] at h1 h2 hlo
        exact decide_eq_true ⟨h1, hlo.trans h2⟩
      change (words B.work).Sublist _
      have := hw1.filter (fun u => D4.inside B.span u.s)
      rwa [List.filter_eq_self.mpr hin] at this
    have hb := layer_cont hd L p (by omega) hr r hs hP hfix hl hsub
      (P12.unit_physical x w r.src β σ)
    simpa [r, D4.restrictTo, hint] using hb

def replayCost (I : Part d t) := (3 * replayUnit d) ^ degTotal I.intrinsic * thetaW d ^ cont I

lemma weight_cont (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (w : Word d x.t) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w) {I : Part d x.t} (hI : I ∈ c)
    (σ : Finset x.V) (a : List (Option ℕ)) :
    Outer.weight L p x w σ I.hist a ≤ replayCost I := by
  have hsum := Outer.total L p x w σ I.hist {a}
  rw [sum_singleton] at hsum
  refine hsum.trans ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := D3.Beta d x.t)))]
  calc
    _ ≤ ∑ _ : D3.Beta d x.t, replayCost I :=
      sum_le_sum fun β _ => placement_table_cont hd Q L p x w hr hg hc hI σ β
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

end CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX
end
