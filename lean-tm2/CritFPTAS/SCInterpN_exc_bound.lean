import CritFPTAS.SCInterpBasic

/-!
# SC-INTERP node proof: `[EXC]` (`exc_bound`)

Frozen statement: `CritFPTAS/SCInterpNodes.lean:38`; source: `proof/interpolation.md:91,95,136`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp
namespace N

open Finset AH

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-! ## §1. Parameter and factor bounds -/

private lemma one_le_inv_qd : (1 : ℝ) ≤ (qd d)⁻¹ := by
  rw [one_le_inv₀ (qd_pos hd)]
  exact (qd_lt_one hd).le

private lemma inv_qd_le_two : (qd d)⁻¹ ≤ 2 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  unfold qd
  rw [inv_div, div_le_iff₀ hdm1]
  linarith

private lemma inv_qd_sub_one_pos : 0 < (qd d)⁻¹ - 1 := by
  have h1 : qd d < 1 := qd_lt_one hd
  have hq : 0 < qd d := qd_pos hd
  have : 1 < (qd d)⁻¹ := (one_lt_inv₀ hq).2 h1
  linarith

private lemma inv_qd_sub_one_le_one : (qd d)⁻¹ - 1 ≤ 1 := by
  linarith [inv_qd_le_two hd]

private lemma xsp_expand_C {V : Type*} [DecidableEq V] (I : Finset V) (v : V) (a : ℂ) :
    1 + a * ((Xsp (d := d) I (some v) : ℝ) : ℂ) =
      (a / (qd d : ℂ)) * (if v ∈ I then 0 else 1) + (1 - a) := by
  unfold Xsp spinO spinV
  by_cases hv : v ∈ I
  · simp [hv]; ring
  · simp only [hv, if_false, sub_zero, one_div]
    push_cast
    ring

private lemma xsp_one_C {V : Type*} [DecidableEq V] (I : Finset V) (v : V) :
    1 + (1 : ℂ) * ((Xsp (d := d) I (some v) : ℝ) : ℂ) =
      if v ∈ I then 0 else ((qd d)⁻¹ : ℂ) := by
  unfold Xsp spinO spinV
  by_cases hv : v ∈ I
  · simp [hv]
  · simp [hv]

private lemma xsp_one_R {V : Type*} [DecidableEq V] (I : Finset V) (v : V) :
    1 + (1 : ℝ) * Xsp (d := d) I (some v) = if v ∈ I then 0 else (qd d)⁻¹ := by
  unfold Xsp spinO spinV
  by_cases hv : v ∈ I
  · simp [hv]
  · simp [hv]

private lemma one_add_mul_xsp_nonneg {V : Type*} [DecidableEq V] (I : Finset V) (o : Option V)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 0 ≤ 1 + a * Xsp (d := d) I o := by
  have hpos := inv_qd_sub_one_pos hd
  unfold Xsp
  cases o with
  | none =>
    simp only [spinO, sub_zero, one_div]
    nlinarith
  | some v =>
    unfold spinO spinV
    by_cases hv : v ∈ I
    · simp only [hv, if_true, sub_self, zero_div, zero_sub]
      linarith
    · simp only [hv, if_false, sub_zero, one_div]
      nlinarith

private lemma one_le_one_add_mul_xsp_of_spinO_zero {V : Type*} [DecidableEq V] (I : Finset V)
    (o : Option V) (h0 : spinO I o = 0) {a : ℝ} (ha0 : 0 ≤ a) :
    1 ≤ 1 + a * Xsp (d := d) I o := by
  have hpos := inv_qd_sub_one_pos hd
  unfold Xsp
  rw [h0, sub_zero, one_div]
  nlinarith

omit hd in
private lemma norm_one_sub_le_five {a : ℂ} (ha : ‖a‖ ≤ 4) : ‖1 - a‖ ≤ 5 := by
  calc ‖1 - a‖ ≤ ‖(1 : ℂ)‖ + ‖a‖ := norm_sub_le 1 a
    _ ≤ 1 + 4 := by simp [ha]
    _ = 5 := by norm_num

private lemma norm_one_add_const_xsp_le_five {a : ℂ} (ha : ‖a‖ ≤ 4) :
    ‖1 + a * ((((1 : ℝ) / qd d - 1 : ℝ) : ℂ))‖ ≤ 5 := by
  have hpos := inv_qd_sub_one_pos hd
  have hle := inv_qd_sub_one_le_one hd
  have h1 : ‖(((1 : ℝ) / qd d - 1 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, one_div, abs_of_pos hpos]
    exact hle
  calc ‖1 + a * ((((1 : ℝ) / qd d - 1 : ℝ) : ℂ))‖
      ≤ ‖(1 : ℂ)‖ + ‖a * ((((1 : ℝ) / qd d - 1 : ℝ) : ℂ))‖ := norm_add_le _ _
    _ = 1 + ‖a‖ * ‖(((1 : ℝ) / qd d - 1 : ℝ) : ℂ)‖ := by rw [norm_one, norm_mul]
    _ ≤ 1 + 4 * 1 := by
        gcongr
    _ = 5 := by norm_num

private lemma norm_div_qd_add_one_sub_le {a : ℂ} (ha : ‖a‖ ≤ 4) :
    ‖a / (qd d : ℂ)‖ + ‖1 - a‖ ≤ 13 := by
  have hq : 0 < qd d := qd_pos hd
  have h2 : (qd d)⁻¹ ≤ 2 := inv_qd_le_two hd
  have hdiv : ‖a / (qd d : ℂ)‖ ≤ 8 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq, div_eq_mul_inv]
    calc ‖a‖ * (qd d)⁻¹ ≤ 4 * 2 := mul_le_mul ha h2 (inv_nonneg.2 hq.le) (by norm_num)
      _ = 8 := by norm_num
  linarith [norm_one_sub_le_five ha]

/-! ## §2. Independent sets and subgraph helpers -/

omit hd in
private lemma indepSets_GS_eq_G {V : Type*} [DecidableEq V] (P : DirectedProblem V d)
    {T : Finset V} (hT : T ⊆ P.S) : indepSets P.GS T = indepSets P.G T := by
  ext I
  simp only [indepSets, mem_filter, mem_powerset]
  refine and_congr_right fun hIT => ?_
  unfold IsIndep DirectedProblem.GS
  constructor
  · intro h x hx y hy hadj
    exact h x hx y hy ⟨hadj, hT (hIT hx), hT (hIT hy)⟩
  · intro h x hx y hy hadj
    exact h x hx y hy hadj.1

omit hd in
private lemma Z_GS_eq_G {V : Type*} [DecidableEq V] (P : DirectedProblem V d) (lam : ℝ)
    {T : Finset V} (hT : T ⊆ P.S) : Z P.GS lam T = Z P.G lam T := by
  unfold Z
  rw [indepSets_GS_eq_G P hT]

omit hd in
private lemma indepSets_filter_disjoint {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T U : Finset V) :
    (indepSets G T).filter (fun J => Disjoint J U) = indepSets G (T \ U) := by
  ext J
  simp only [mem_filter, indepSets, mem_powerset, subset_sdiff]
  tauto

omit hd in
private lemma sum_indepSets_split {V α : Type*} [DecidableEq V] [AddCommMonoid α]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : Finset V} {v : V} (hv : v ∈ T)
    (g : Finset V → α) :
    ∑ I ∈ indepSets G T, g I =
      ∑ J ∈ indepSets G (T.erase v), g J + ∑ J ∈ indepSets G (delN G T v), g (insert v J) := by
  rw [← sum_filter_add_sum_filter_not (indepSets G T) (fun I => v ∈ I), add_comm]
  congr 1
  · congr 1
    ext I
    simp only [mem_filter, indepSets, mem_powerset]
    constructor
    · rintro ⟨⟨hIT, hI⟩, hvI⟩
      exact ⟨fun x hx => mem_erase.2 ⟨fun h => hvI (h ▸ hx), hIT hx⟩, hI⟩
    · rintro ⟨hIT, hI⟩
      refine ⟨⟨fun x hx => (mem_erase.1 (hIT hx)).2, hI⟩, fun h => ?_⟩
      exact (mem_erase.1 (hIT h)).1 rfl
  · refine sum_bij' (fun I _ => I.erase v) (fun J _ => insert v J) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      rw [mem_filter, SCClock.mem_indepSets] at hI
      obtain ⟨⟨hIT, hI⟩, hvI⟩ := hI
      rw [SCClock.mem_indepSets]
      refine ⟨fun u hu => ?_, fun x hx y hy => hI x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩
      have hu' := mem_erase.1 hu
      unfold delN
      rw [mem_filter, mem_erase]
      exact ⟨⟨hu'.1, hIT hu'.2⟩, hI v hvI u hu'.2⟩
    · intro J hJ
      rw [SCClock.mem_indepSets] at hJ
      obtain ⟨hJT, hJ⟩ := hJ
      have hJT' : ∀ u ∈ J, u ≠ v ∧ u ∈ T ∧ ¬ G.Adj v u := by
        intro u hu
        have := hJT hu
        unfold delN at this
        rw [mem_filter, mem_erase] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      rw [mem_filter, SCClock.mem_indepSets]
      refine ⟨⟨?_, ?_⟩, mem_insert_self v J⟩
      · intro u hu
        rcases mem_insert.1 hu with rfl | hu
        · exact hv
        · exact (hJT' u hu).2.1
      · intro x hx y hy
        rcases mem_insert.1 hx with hx | hx <;> rcases mem_insert.1 hy with hy | hy
        · rw [hx, hy]; exact G.irrefl
        · rw [hx]; exact (hJT' y hy).2.2
        · rw [hy]; exact fun h => (hJT' x hx).2.2 h.symm
        · exact hJ x hx y hy
    · intro I hI
      exact insert_erase (mem_filter.1 hI).2
    · intro J hJ
      apply erase_insert
      intro hvJ
      have := (SCClock.mem_indepSets.1 hJ).1 hvJ
      unfold delN at this
      rw [mem_filter, mem_erase] at this
      exact this.1.1 rfl
    · intro I hI
      rw [insert_erase (mem_filter.1 hI).2]

omit hd in
private lemma prod_ite_zero_const {V R : Type*} [DecidableEq V] [CommSemiring R]
    (J U : Finset V) (c : R) :
    ∏ i ∈ U, (if i ∈ J then (0 : R) else c) = if Disjoint J U then c ^ U.card else 0 := by
  by_cases hD : Disjoint J U
  · rw [if_pos hD]
    have h1 : ∀ i ∈ U, (if i ∈ J then (0 : R) else c) = c := fun i hi =>
      if_neg (Finset.disjoint_right.1 hD hi)
    rw [prod_congr rfl h1, prod_const]
  · rw [if_neg hD]
    rw [Finset.not_disjoint_iff] at hD
    obtain ⟨i, hiJ, hiU⟩ := hD
    exact prod_eq_zero hiU (if_pos hiJ)

omit hd in
private lemma prod_ite_image_zero_one {ι V R : Type*} [DecidableEq V] [CommSemiring R]
    (J : Finset V) (A : Finset ι) (f : ι → V) :
    ∏ p ∈ A, (if f p ∈ J then (0 : R) else 1) = if Disjoint J (A.image f) then 1 else 0 := by
  by_cases hD : Disjoint J (A.image f)
  · rw [if_pos hD]
    refine prod_eq_one fun p hp => ?_
    exact if_neg (Finset.disjoint_right.1 hD (mem_image_of_mem f hp))
  · rw [if_neg hD]
    rw [Finset.not_disjoint_iff] at hD
    obtain ⟨v, hvJ, hvIm⟩ := hD
    obtain ⟨p, hpA, rfl⟩ := mem_image.1 hvIm
    exact prod_eq_zero hpA (if_pos hvJ)

omit hd in
private lemma sum_indepSets_erase_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 ≤ lam) (A : Finset V) (v : V) (g : Finset V → ℝ)
    (hg0 : ∀ J, 0 ≤ g J) (hgv : ∀ J, g (insert v J) = g J) :
    ∑ J ∈ indepSets G A, lam ^ J.card * g J ≤
      (1 + lam) * ∑ J ∈ indepSets G (A.erase v), lam ^ J.card * g J := by
  by_cases hv : v ∈ A
  · rw [sum_indepSets_split G hv]
    have h2 : ∑ J ∈ indepSets G (delN G A v), lam ^ (insert v J).card * g (insert v J) =
        lam * ∑ J ∈ indepSets G (delN G A v), lam ^ J.card * g J := by
      rw [mul_sum]
      refine sum_congr rfl fun J hJ => ?_
      have hvJ : v ∉ J := by
        intro h
        have := (SCClock.mem_indepSets.1 hJ).1 h
        unfold delN at this
        rw [mem_filter, mem_erase] at this
        exact this.1.1 rfl
      rw [card_insert_of_notMem hvJ, pow_succ', hgv J, mul_assoc]
    rw [h2]
    have hsub : indepSets G (delN G A v) ⊆ indepSets G (A.erase v) := by
      intro J hJ
      rw [SCClock.mem_indepSets] at hJ ⊢
      exact ⟨hJ.1.trans (filter_subset _ _), hJ.2⟩
    have hle : ∑ J ∈ indepSets G (delN G A v), lam ^ J.card * g J ≤
        ∑ J ∈ indepSets G (A.erase v), lam ^ J.card * g J :=
      sum_le_sum_of_subset_of_nonneg hsub fun J _ _ => mul_nonneg (pow_nonneg hlam _) (hg0 J)
    nlinarith
  · rw [erase_eq_of_notMem hv]
    have hnn : 0 ≤ ∑ J ∈ indepSets G A, lam ^ J.card * g J :=
      sum_nonneg fun J _ => mul_nonneg (pow_nonneg hlam _) (hg0 J)
    nlinarith

omit hd in
private lemma sum_indepSets_sdiff_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 ≤ lam) (A B : Finset V) (g : Finset V → ℝ)
    (hg0 : ∀ J, 0 ≤ g J) (hgB : ∀ v ∈ B, ∀ J, g (insert v J) = g J) :
    ∑ J ∈ indepSets G A, lam ^ J.card * g J ≤
      (1 + lam) ^ B.card * ∑ J ∈ indepSets G (A \ B), lam ^ J.card * g J := by
  induction B using Finset.induction_on generalizing A with
  | empty => simp
  | @insert v B hvB ih =>
    rw [card_insert_of_notMem hvB, pow_succ']
    have hstep := sum_indepSets_erase_le G hlam A v g hg0 (hgB v (mem_insert_self v B))
    have hih := ih (A.erase v) (fun u hu => hgB u (mem_insert_of_mem hu))
    have hset : A.erase v \ B = A \ insert v B := by
      ext x
      simp only [mem_sdiff, mem_erase, mem_insert]
      tauto
    rw [hset] at hih
    calc ∑ J ∈ indepSets G A, lam ^ J.card * g J
        ≤ (1 + lam) * ∑ J ∈ indepSets G (A.erase v), lam ^ J.card * g J := hstep
      _ ≤ (1 + lam) * ((1 + lam) ^ B.card * ∑ J ∈ indepSets G (A \ insert v B), lam ^ J.card * g J) :=
          mul_le_mul_of_nonneg_left hih (by linarith)
      _ = (1 + lam) * (1 + lam) ^ B.card * ∑ J ∈ indepSets G (A \ insert v B), lam ^ J.card * g J := by
          ring

/-! ## §3. Bare run and path geometry -/

omit hd in
private lemma bareRun_facts {V : Type*} [DecidableEq V] (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t) (bs : BareState V), P.bareRun w = some bs →
      bs.visited = (SCGreen.barePath P w).toFinset ∧
      bs.cur ∈ bs.visited ∧
      bs.visited ⊆ P.S ∧
      (∀ k : Fin t, ∃ bsk : BareState V,
        bareAt P w k = some bsk ∧ bsk.cur ∈ bs.visited ∧ bsk.cur ≠ bs.cur) ∧
      bs.visited = insert bs.cur ((univ : Finset (Fin t)).image (pivAt P w)) ∧
      bs.cur ∉ (univ : Finset (Fin t)).image (pivAt P w)
  | 0, w, bs, h => by
    simp only [DirectedProblem.bareRun, Option.some.injEq] at h
    subst h
    refine ⟨by simp [SCGreen.barePath], mem_singleton_self _, by simp [P.root_mem],
      fun k => k.elim0, by simp, by simp⟩
  | t + 1, w, bs, h => by
    have h' : (P.bareRun (Fin.tail w)).bind (fun bs0 => P.bareStep bs0 (w 0)) = some bs := h
    obtain ⟨bs0, hbs0, hstep⟩ := Option.bind_eq_some_iff.1 h'
    unfold DirectedProblem.bareStep at hstep
    cases hslot : P.slots bs0.cur bs0.pred ((w 0).1 (w 0).2) with
    | none => simp [hslot] at hstep
    | some u =>
      rw [hslot] at hstep
      dsimp only at hstep
      split_ifs at hstep with hu
      obtain ⟨huS, hunv⟩ := hu
      simp only [Option.some.injEq] at hstep
      subst hstep
      obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := bareRun_facts P (Fin.tail w) bs0 hbs0
      have hpath : SCGreen.barePath P w = u :: SCGreen.barePath P (Fin.tail w) := by
        simp [SCGreen.barePath, h]
      have himg : (univ : Finset (Fin (t + 1))).image (pivAt P w) = bs0.visited := by
        rw [ih5]
        ext x
        simp only [mem_image, mem_univ, true_and, mem_insert]
        constructor
        · rintro ⟨k, rfl⟩
          refine Fin.lastCases ?_ (fun k' => ?_) k
          · left
            unfold pivAt
            rw [bareAt_last, hbs0]
          · right
            exact ⟨k', (pivAt_castSucc P w k').symm⟩
        · rintro (rfl | ⟨k', rfl⟩)
          · refine ⟨Fin.last t, ?_⟩
            unfold pivAt
            rw [bareAt_last, hbs0]
          · exact ⟨k'.castSucc, pivAt_castSucc P w k'⟩
      refine ⟨?_, mem_insert_self _ _, ?_, ?_, ?_, ?_⟩
      · rw [hpath, List.toFinset_cons, ih1]
      · exact insert_subset huS ih3
      · intro k
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · refine ⟨bs0, ?_, mem_insert_of_mem ih2, fun heq => hunv (by dsimp only at heq; rw [← heq]; exact ih2)⟩
          rw [bareAt_last, hbs0]
        · obtain ⟨bsk, hbsk, hmem, _⟩ := ih4 k'
          refine ⟨bsk, ?_, mem_insert_of_mem hmem, fun heq => hunv (by dsimp only at heq; rw [← heq]; exact hmem)⟩
          rw [bareAt_castSucc, hbsk]
      · rw [himg]
      · rw [himg]; exact hunv

omit hd in
private lemma exX_subset_extV {V : Type*} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (l : List V) : SCForest.exX P l ⊆ SCClkRows.extV P l := by
  intro x hx
  simp only [SCForest.exX, SCForest.extRoots, mem_filter, mem_univ, true_and] at hx
  obtain ⟨hxL, _, _, hadj⟩ := hx
  exact mem_sdiff.2 ⟨hadj.2.2, hxL⟩

omit hd in
private lemma slotAt_mem_exX {V : Type*} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {t : ℕ} {w : Word d t} {bs : BareState V} (hbs : P.bareRun w = some bs)
    {k : Fin t} {s : Fin d} {v : V} (hslot : slotAt P w k s = some v)
    (hv : v ∈ SCClkRows.extV P (SCGreen.barePath P w)) :
    v ∈ SCForest.exX P (SCGreen.barePath P w) := by
  obtain ⟨hvis, _, hsub, hbare, _, _⟩ := bareRun_facts P w bs hbs
  obtain ⟨bsk, hbsk, hmem, _⟩ := hbare k
  unfold slotAt at hslot
  rw [hbsk] at hslot
  have hadj : P.G.Adj bsk.cur v := (P.slot_adj bsk.cur bsk.pred s v hslot).1
  rw [SCClkRows.extV, mem_sdiff] at hv
  simp only [SCForest.exX, SCForest.extRoots, mem_filter, mem_univ, true_and]
  exact ⟨hv.2, bsk.cur, hvis ▸ hmem, hadj, hsub hmem, hv.1⟩

omit hd in
private lemma termNbrs_subset_exX_sdiff_ordRoots {V : Type*} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {t : ℕ} {w : Word d t} {bs : BareState V}
    (hbs : P.bareRun w = some bs) :
    (SCClkRows.extV P (SCGreen.barePath P w)).filter (fun x => P.G.Adj (termV P w) x) ⊆
      SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w := by
  obtain ⟨hvis, hcur, hsub, _, _, _⟩ := bareRun_facts P w bs hbs
  have hterm : termV P w = bs.cur := by unfold termV; rw [hbs]
  intro x hx
  rw [mem_filter, SCClkRows.extV, mem_sdiff] at hx
  obtain ⟨⟨hxS, hxL⟩, hadj⟩ := hx
  have hGS : P.GS.Adj (termV P w) x := ⟨hadj, hterm ▸ hsub hcur, hxS⟩
  rw [mem_sdiff]
  refine ⟨?_, ?_⟩
  · simp only [SCForest.exX, SCForest.extRoots, mem_filter, mem_univ, true_and]
    exact ⟨hxL, termV P w, hterm ▸ hvis ▸ hcur, hGS⟩
  · intro hord
    exact (mem_filter.1 hord).2.2 hGS

/-! ## §4. Slot partition and bijection with ordinary roots -/

private def allSidePairs {t : ℕ} (w : Word d t) : Finset (Fin t × Fin d) :=
  ((univ : Finset (Fin t)) ×ˢ (univ : Finset (Fin d))).filter
    (fun p => p.2 ∈ sideSlots (letterAt w p.1))

omit hd in
private lemma prod_allSidePairs {α : Type*} [CommMonoid α] {t : ℕ} (w : Word d t)
    (f : Fin t → Fin d → α) :
    ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k), f k s =
      ∏ p ∈ allSidePairs w, f p.1 p.2 := by
  unfold allSidePairs
  rw [prod_filter, prod_product]
  refine prod_congr rfl fun k _ => ?_
  rw [← prod_filter]
  congr 1
  ext s
  simp

omit hd in
private lemma card_allSidePairs_filter_slotAt {V : Type*} [DecidableEq V]
    (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (i : V) :
    ((allSidePairs w).filter (fun p => slotAt P w p.1 p.2 = some i)).card =
      addrCount P w i := by
  unfold addrCount slotsTo allSidePairs
  rw [filter_filter, card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun k _ => ?_
  have hf : (sideSlots (letterAt w k)).filter (fun s => slotAt P w k s = some i) =
      univ.filter (fun s => s ∈ sideSlots (letterAt w k) ∧ slotAt P w k s = some i) := by
    ext s; simp
  rw [hf, card_eq_sum_ones, sum_filter]

omit hd in
private lemma prod_pairsY_eq {V α : Type*} [Fintype V] [DecidableEq V] [CommMonoid α]
    (P : DirectedProblem V d) {t : ℕ} (w : Word d t) {Y : Finset V} (hY : Y ⊆ ordRoots P w)
    (F : Fin t → Fin d → Option V → α) (G : V → α)
    (hmatch : ∀ k, ∀ s ∈ sideSlots (letterAt w k), ∀ i ∈ Y, slotAt P w k s = some i →
      F k s (some i) = G i) :
    ∏ p ∈ (allSidePairs w).filter (fun p => ∃ i ∈ Y, slotAt P w p.1 p.2 = some i),
        F p.1 p.2 (slotAt P w p.1 p.2) =
      ∏ i ∈ Y, G i := by
  refine prod_bij (fun p _ => (slotAt P w p.1 p.2).getD P.root) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, i, hiY, hslot⟩ := mem_filter.1 hp
    simpa [hslot] using hiY
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hp₁A, i₁, hi₁, hs₁⟩ := mem_filter.1 hp₁
    obtain ⟨hp₂A, i₂, hi₂, hs₂⟩ := mem_filter.1 hp₂
    simp only [hs₁, hs₂, Option.getD_some] at heq
    subst heq
    have hcard : ((allSidePairs w).filter (fun p => slotAt P w p.1 p.2 = some i₁)).card = 1 := by
      rw [card_allSidePairs_filter_slotAt]
      exact (mem_filter.1 (hY hi₁)).2.1
    exact Finset.card_le_one.1 hcard.le p₁ (mem_filter.2 ⟨hp₁A, hs₁⟩) p₂ (mem_filter.2 ⟨hp₂A, hs₂⟩)
  · intro i hiY
    have hcard : ((allSidePairs w).filter (fun p => slotAt P w p.1 p.2 = some i)).card = 1 := by
      rw [card_allSidePairs_filter_slotAt]
      exact (mem_filter.1 (hY hiY)).2.1
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < ((allSidePairs w).filter
      (fun p => slotAt P w p.1 p.2 = some i)).card)
    obtain ⟨hpA, hslot⟩ := mem_filter.1 hp
    refine ⟨p, mem_filter.2 ⟨hpA, i, hiY, hslot⟩, by simp [hslot]⟩
  · intro p hp
    obtain ⟨hpA, i, hiY, hslot⟩ := mem_filter.1 hp
    have hs : p.2 ∈ sideSlots (letterAt w p.1) := (mem_filter.1 hpA).2
    simp only [hslot, Option.getD_some]
    exact hmatch p.1 p.2 hs i hiY hslot

omit hd in
private lemma card_pairsExc_le {V : Type*} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (Y : Finset V) :
    ((allSidePairs w) \
      (allSidePairs w).filter (fun p => ∃ i ∈ Y, slotAt P w p.1 p.2 = some i)).card ≤
      nExc P w + (ordRoots P w \ Y).card := by
  set Pairs := allSidePairs w
  set PairsY := Pairs.filter (fun p => ∃ i ∈ Y, slotAt P w p.1 p.2 = some i)
  set PairsOrdDiff := Pairs.filter (fun p => ∃ i ∈ ordRoots P w \ Y, slotAt P w p.1 p.2 = some i)
  set PairsExcS := Pairs.filter (fun p => ∀ i ∈ ordRoots P w, slotAt P w p.1 p.2 ≠ some i)
  have hsub : Pairs \ PairsY ⊆ PairsExcS ∪ PairsOrdDiff := by
    intro p hp
    rw [mem_sdiff] at hp
    obtain ⟨hpP, hpY⟩ := hp
    rw [mem_union]
    by_cases h : ∃ i ∈ ordRoots P w, slotAt P w p.1 p.2 = some i
    · right
      obtain ⟨i, hiO, hslot⟩ := h
      have hiY : i ∉ Y := fun hc => hpY (mem_filter.2 ⟨hpP, i, hc, hslot⟩)
      exact mem_filter.2 ⟨hpP, i, mem_sdiff.2 ⟨hiO, hiY⟩, hslot⟩
    · left
      push Not at h
      exact mem_filter.2 ⟨hpP, h⟩
  have hcard1 : PairsExcS.card = ∑ k : Fin t, (excSlots P w k).card := by
    simp only [PairsExcS, Pairs, allSidePairs, excSlots, filter_filter, card_eq_sum_ones,
      sum_filter, sum_product]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_filter, ← sum_filter]
    congr 1
    ext s
    simp
  have hcard2 : PairsOrdDiff.card ≤ (ordRoots P w \ Y).card := by
    refine card_le_card_of_injOn (fun p => (slotAt P w p.1 p.2).getD P.root) ?_ ?_
    · intro p hp
      obtain ⟨_, i, hi, hslot⟩ := mem_filter.1 hp
      simpa [hslot] using hi
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hp₁A, i₁, hi₁, hs₁⟩ := mem_filter.1 hp₁
      obtain ⟨hp₂A, i₂, hi₂, hs₂⟩ := mem_filter.1 hp₂
      simp only [hs₁, hs₂, Option.getD_some] at heq
      subst heq
      have hcard : ((allSidePairs w).filter (fun p => slotAt P w p.1 p.2 = some i₁)).card = 1 := by
        rw [card_allSidePairs_filter_slotAt]
        exact (mem_filter.1 (mem_sdiff.1 hi₁).1).2.1
      exact Finset.card_le_one.1 hcard.le p₁ (mem_filter.2 ⟨hp₁A, hs₁⟩) p₂ (mem_filter.2 ⟨hp₂A, hs₂⟩)
  calc (Pairs \ PairsY).card
      ≤ (PairsExcS ∪ PairsOrdDiff).card := card_le_card hsub
    _ ≤ PairsExcS.card + PairsOrdDiff.card := card_union_le _ _
    _ ≤ nExc P w + (ordRoots P w \ Y).card := by
        unfold nExc
        omega

omit hd in
private lemma card_exX_sdiff_le {V : Type*} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (Y : Finset V) :
    (SCForest.exX P (SCGreen.barePath P w) \ Y).card ≤
      nExc P w + (ordRoots P w \ Y).card := by
  have hsub : SCForest.exX P (SCGreen.barePath P w) \ Y ⊆
      (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w) ∪ (ordRoots P w \ Y) := by
    intro x hx
    rw [mem_sdiff] at hx
    rw [mem_union, mem_sdiff, mem_sdiff]
    by_cases h : x ∈ ordRoots P w
    · exact Or.inr ⟨h, hx.2⟩
    · exact Or.inl ⟨hx.1, h⟩
  calc (SCForest.exX P (SCGreen.barePath P w) \ Y).card
      ≤ ((SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w) ∪ (ordRoots P w \ Y)).card :=
        card_le_card hsub
    _ ≤ (SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w).card + (ordRoots P w \ Y).card :=
        card_union_le _ _
    _ ≤ nExc P w + (ordRoots P w \ Y).card := by
        unfold nExc
        omega

/-! ## §5. Rewriting `Hlab`, `Kext * labFC`, and `Kext * labF` -/

private lemma Hlab_eq_pref_mul {V : Type*} [DecidableEq V] (P : DirectedProblem V d)
    (Dp : V → ℝ) (rb bexp : ℕ) {t : ℕ} (w : Word d t) {bs : BareState V}
    (hbs : P.bareRun w = some bs) (lab : Fin t → Fin d → ℂ) :
    Hlab P Dp rb bexp w lab =
      ((P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t / Z P.G (lamc d) P.S : ℝ) : ℂ) *
        ∑ I ∈ indepSets P.G (P.S \ (univ : Finset (Fin t)).image (pivAt P w)),
          ((lamc d ^ I.card : ℝ) : ℂ) *
            ∏ p ∈ allSidePairs w, (1 + lab p.1 p.2 * ((Xsp (d := d) I (slotAt P w p.1 p.2) : ℝ) : ℂ)) := by
  unfold Hlab
  rw [if_pos (by simp [hbs])]
  set Pdep := (univ : Finset (Fin t)).image (pivAt P w)
  have hind : ∀ I ∈ indepSets P.G P.S,
      ∏ k : Fin t, (1 - spinV I (pivAt P w k)) = if Disjoint I Pdep then 1 else 0 := by
    intro I _
    by_cases hD : Disjoint I Pdep
    · rw [if_pos hD]
      refine prod_eq_one fun k _ => ?_
      have hk : pivAt P w k ∉ I := Finset.disjoint_right.1 hD (mem_image_of_mem _ (mem_univ k))
      simp [spinV, hk]
    · rw [if_neg hD]
      rw [Finset.not_disjoint_iff] at hD
      obtain ⟨v, hvI, hvP⟩ := hD
      obtain ⟨k, _, rfl⟩ := mem_image.1 hvP
      exact prod_eq_zero (mem_univ k) (by simp [spinV, hvI])
  have hsum : ∑ I ∈ indepSets P.G P.S,
      ((gibbsW P I * ∏ k : Fin t, (1 - spinV I (pivAt P w k)) : ℝ) : ℂ) *
        ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
          (1 + lab k s * ((Xsp (d := d) I (slotAt P w k s) : ℝ) : ℂ)) =
      ((Z P.G (lamc d) P.S : ℝ) : ℂ)⁻¹ *
        ∑ I ∈ indepSets P.G (P.S \ Pdep), ((lamc d ^ I.card : ℝ) : ℂ) *
          ∏ p ∈ allSidePairs w,
            (1 + lab p.1 p.2 * ((Xsp (d := d) I (slotAt P w p.1 p.2) : ℝ) : ℂ)) := by
    rw [← indepSets_filter_disjoint P.G P.S Pdep, mul_sum, sum_filter]
    refine sum_congr rfl fun I hI => ?_
    rw [hind I hI, prod_allSidePairs]
    unfold gibbsW
    by_cases hD : Disjoint I Pdep
    · simp only [if_pos hD, mul_one, div_eq_inv_mul]
      push_cast
      ring
    · simp [hD]
  rw [hsum]
  push_cast
  ring

private lemma labFC_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (l : List V) (u : V → ℂ) :
    labFC P l u =
      ((Z P.G (lamc d) (SCClkRows.extV P l) : ℝ) : ℂ)⁻¹ *
        ∑ J ∈ indepSets P.G (SCClkRows.extV P l),
          ((lamc d ^ J.card : ℝ) : ℂ) *
            ∏ i ∈ SCForest.exX P l, (1 + u i * ((Xsp (d := d) J (some i) : ℝ) : ℂ)) := by
  have hext : SCClkRows.extV P l ⊆ P.S := sdiff_subset
  unfold labFC maEvalC SCScores.labCoef SCClock.hcE
  rw [SCClock.Zw_const, Z_GS_eq_G P (lamc d) hext, indepSets_GS_eq_G P hext]
  have h1 : ∀ D ∈ (SCForest.exX P l).powerset,
      (((∑ J ∈ indepSets P.G (SCClkRows.extV P l),
          (∏ _v ∈ J, lamc d) * ∏ i ∈ D, Xsp (d := d) J (some i)) /
        Z P.G (lamc d) (SCClkRows.extV P l) : ℝ) : ℂ) * ∏ i ∈ D, u i =
      ((Z P.G (lamc d) (SCClkRows.extV P l) : ℝ) : ℂ)⁻¹ *
        ∑ J ∈ indepSets P.G (SCClkRows.extV P l),
          ((lamc d ^ J.card : ℝ) : ℂ) * ∏ i ∈ D, (u i * ((Xsp (d := d) J (some i) : ℝ) : ℂ)) := by
    intro D _
    simp only [prod_const, div_eq_inv_mul]
    push_cast
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun J _ => ?_
    rw [prod_mul_distrib]
    ring
  rw [sum_congr rfl h1, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun J _ => ?_
  rw [← mul_sum, Finset.prod_one_add]

private lemma Kext_mul_labFC_pinGlue {V : Type*} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℝ) (rb bexp : ℕ) {t : ℕ} (w : Word d t)
    {Y U : Finset V} (hY : Y ⊆ SCForest.exX P (SCGreen.barePath P w))
    (hU : U ⊆ SCForest.exX P (SCGreen.barePath P w) \ Y) (u : V → ℂ) :
    (Kext P Dp rb bexp w : ℂ) * labFC P (SCGreen.barePath P w) (pinGlue Y u U) =
      ((P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t / Z P.G (lamc d) P.S : ℝ) : ℂ) *
        (((qd d)⁻¹ : ℂ) ^ U.card *
          ∑ J ∈ indepSets P.G (SCClkRows.extV P (SCGreen.barePath P w) \ U),
            ((lamc d ^ J.card : ℝ) : ℂ) *
              ∏ i ∈ Y, (1 + u i * ((Xsp (d := d) J (some i) : ℝ) : ℂ))) := by
  set l := SCGreen.barePath P w
  set X := SCForest.exX P l
  set E := SCClkRows.extV P l
  have hZne : ((Z P.G (lamc d) E : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Z_pos (G := P.G) (lamc_pos hd).le E).ne'
  rw [labFC_eq_sum hd P l (pinGlue Y u U)]
  have hK : (Kext P Dp rb bexp w : ℂ) * ((Z P.G (lamc d) E : ℝ) : ℂ)⁻¹ =
      ((P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t / Z P.G (lamc d) P.S : ℝ) : ℂ) := by
    unfold Kext
    change ((P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t *
        (Z P.G (lamc d) E / Z P.G (lamc d) P.S) : ℝ) : ℂ) *
      ((Z P.G (lamc d) E : ℝ) : ℂ)⁻¹ = _
    push_cast
    field_simp [hZne]
  rw [← mul_assoc, hK]
  congr 1
  have hdisUY : Disjoint U Y := Finset.disjoint_left.2 fun x hxU hxY => (mem_sdiff.1 (hU hxU)).2 hxY
  have hYU : Y ∪ U ⊆ X := union_subset hY (hU.trans sdiff_subset)
  have hprod : ∀ J : Finset V,
      ∏ i ∈ X, (1 + pinGlue Y u U i * ((Xsp (d := d) J (some i) : ℝ) : ℂ)) =
        (if Disjoint J U then ((qd d)⁻¹ : ℂ) ^ U.card else 0) *
          ∏ i ∈ Y, (1 + u i * ((Xsp (d := d) J (some i) : ℝ) : ℂ)) := by
    intro J
    rw [← prod_sdiff hYU, prod_union hdisUY.symm]
    have hrest : ∏ i ∈ X \ (Y ∪ U),
        (1 + pinGlue Y u U i * ((Xsp (d := d) J (some i) : ℝ) : ℂ)) = 1 := by
      refine prod_eq_one fun i hi => ?_
      have hi' := (mem_sdiff.1 hi).2
      rw [mem_union, not_or] at hi'
      simp [pinGlue, hi'.1, hi'.2]
    have hYfac : ∏ i ∈ Y, (1 + pinGlue Y u U i * ((Xsp (d := d) J (some i) : ℝ) : ℂ)) =
        ∏ i ∈ Y, (1 + u i * ((Xsp (d := d) J (some i) : ℝ) : ℂ)) :=
      prod_congr rfl fun i hi => by simp [pinGlue, hi]
    have hUfac : ∏ i ∈ U, (1 + pinGlue Y u U i * ((Xsp (d := d) J (some i) : ℝ) : ℂ)) =
        if Disjoint J U then ((qd d)⁻¹ : ℂ) ^ U.card else 0 := by
      rw [← prod_ite_zero_const J U ((qd d)⁻¹ : ℂ)]
      refine prod_congr rfl fun i hi => ?_
      have hiY : i ∉ Y := Finset.disjoint_left.1 hdisUY hi
      simp only [pinGlue, if_neg hiY, if_pos hi]
      exact xsp_one_C hd J i
    rw [hrest, one_mul, hYfac, hUfac, mul_comm]
  rw [← indepSets_filter_disjoint P.G E U, mul_sum, sum_filter]
  refine sum_congr rfl fun J _ => ?_
  rw [show ∏ i ∈ SCForest.exX P l, (1 + pinGlue Y u U i * ((Xsp (d := d) J (some i) : ℝ) : ℂ)) =
      (if Disjoint J U then ((qd d)⁻¹ : ℂ) ^ U.card else 0) *
        ∏ i ∈ Y, (1 + u i * ((Xsp (d := d) J (some i) : ℝ) : ℂ)) from hprod J]
  by_cases hD : Disjoint J U
  · simp only [if_pos hD]; ring
  · simp [hD]

private lemma Kext_mul_labF_pinGlue {V : Type*} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (Dp : V → ℝ) (rb bexp : ℕ) {t : ℕ} (w : Word d t)
    {Y U : Finset V} (hY : Y ⊆ SCForest.exX P (SCGreen.barePath P w))
    (hU : U ⊆ SCForest.exX P (SCGreen.barePath P w) \ Y) (u : V → ℝ) :
    Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w) (pinGlue Y u U) =
      (P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t / Z P.G (lamc d) P.S) *
        ((qd d)⁻¹ ^ U.card *
          ∑ J ∈ indepSets P.G (SCClkRows.extV P (SCGreen.barePath P w) \ U),
            lamc d ^ J.card * ∏ i ∈ Y, (1 + u i * Xsp (d := d) J (some i))) := by
  have hC := Kext_mul_labFC_pinGlue hd P Dp rb bexp w hY hU (fun i => (u i : ℂ))
  have hpg : pinGlue Y (fun i => (u i : ℂ)) U = fun i => ((pinGlue Y u U i : ℝ) : ℂ) := by
    funext i
    by_cases h1 : i ∈ Y <;> by_cases h2 : i ∈ U <;> simp [pinGlue, h1, h2]
  rw [hpg, labFC_ofReal] at hC
  exact_mod_cast hC

/-! ## §6. Complex upper bound (Part (a)) -/

private lemma exc_partA_branch {V : Type*} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {t : ℕ} (w : Word d t) {bs : BareState V}
    (_hbs : P.bareRun w = some bs) {Y : Finset V} (_hY : Y ⊆ ordRoots P w)
    (lab : Fin t → Fin d → ℂ) (u : V → ℂ) (hlab : ∀ k s, ‖lab k s‖ ≤ 4)
    (PairsX : Finset (Fin t × Fin d))
    (hPX : ∀ p ∈ PairsX, ∃ v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y,
      slotAt P w p.1 p.2 = some v)
    (R : Finset V) (hR : R ⊆ SCForest.exX P (SCGreen.barePath P w) \ Y) :
    ‖∑ J ∈ indepSets P.G (SCClkRows.extV P (SCGreen.barePath P w) \ R),
        ((lamc d ^ J.card : ℝ) : ℂ) *
          (∏ i ∈ Y, (1 + u i * ((Xsp (d := d) J (some i) : ℝ) : ℂ))) *
          ∏ p ∈ PairsX, (1 + lab p.1 p.2 * ((Xsp (d := d) J (slotAt P w p.1 p.2) : ℝ) : ℂ))‖ ≤
      (13 : ℝ) ^ PairsX.card *
        ∑ U ∈ (SCForest.exX P (SCGreen.barePath P w) \ Y).powerset,
          ‖((qd d)⁻¹ : ℂ) ^ U.card *
            ∑ J ∈ indepSets P.G (SCClkRows.extV P (SCGreen.barePath P w) \ U),
              ((lamc d ^ J.card : ℝ) : ℂ) *
                ∏ i ∈ Y, (1 + u i * ((Xsp (d := d) J (some i) : ℝ) : ℂ))‖ := by
  set l := SCGreen.barePath P w
  set X := SCForest.exX P l
  set E := SCClkRows.extV P l
  set slotV : Fin t × Fin d → V := fun p => (slotAt P w p.1 p.2).getD P.root
  set FY : Finset V → ℂ := fun J => ∏ i ∈ Y, (1 + u i * ((Xsp (d := d) J (some i) : ℝ) : ℂ))
  set T : Finset V → ℂ := fun U =>
    ∑ J ∈ indepSets P.G (E \ U), ((lamc d ^ J.card : ℝ) : ℂ) * FY J
  set sumS : ℝ := ∑ U ∈ (X \ Y).powerset, ‖((qd d)⁻¹ : ℂ) ^ U.card * T U‖
  have hslotV : ∀ p ∈ PairsX, slotAt P w p.1 p.2 = some (slotV p) ∧ slotV p ∈ X \ Y := by
    intro p hp
    obtain ⟨v, hv, hsv⟩ := hPX p hp
    have hv' : slotV p = v := by simp [slotV, hsv]
    exact ⟨hv'.symm ▸ hsv, hv'.symm ▸ hv⟩
  have hexp : ∀ J : Finset V,
      ∏ p ∈ PairsX, (1 + lab p.1 p.2 * ((Xsp (d := d) J (slotAt P w p.1 p.2) : ℝ) : ℂ)) =
        ∑ A ∈ PairsX.powerset,
          ((∏ p ∈ A, lab p.1 p.2 / (qd d : ℂ)) * ∏ p ∈ PairsX \ A, (1 - lab p.1 p.2)) *
            (if Disjoint J (A.image slotV) then 1 else 0) := by
    intro J
    have hrew : ∀ p ∈ PairsX,
        1 + lab p.1 p.2 * ((Xsp (d := d) J (slotAt P w p.1 p.2) : ℝ) : ℂ) =
          (lab p.1 p.2 / (qd d : ℂ)) * (if slotV p ∈ J then 0 else 1) + (1 - lab p.1 p.2) := by
      intro p hp
      rw [(hslotV p hp).1]
      exact xsp_expand_C hd J (slotV p) (lab p.1 p.2)
    rw [prod_congr rfl hrew, Finset.prod_add]
    refine sum_congr rfl fun A _ => ?_
    rw [prod_mul_distrib, prod_ite_image_zero_one]
    ring
  have hsum_eq : ∑ J ∈ indepSets P.G (E \ R),
      ((lamc d ^ J.card : ℝ) : ℂ) * FY J *
        ∏ p ∈ PairsX, (1 + lab p.1 p.2 * ((Xsp (d := d) J (slotAt P w p.1 p.2) : ℝ) : ℂ)) =
      ∑ A ∈ PairsX.powerset,
        ((∏ p ∈ A, lab p.1 p.2 / (qd d : ℂ)) * ∏ p ∈ PairsX \ A, (1 - lab p.1 p.2)) *
          T (R ∪ A.image slotV) := by
    simp_rw [hexp, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    have hset : E \ (R ∪ A.image slotV) = (E \ R) \ A.image slotV := by
      ext x; simp only [mem_sdiff, mem_union]; tauto
    rw [show T (R ∪ A.image slotV) =
        ∑ J ∈ indepSets P.G ((E \ R) \ A.image slotV), ((lamc d ^ J.card : ℝ) : ℂ) * FY J by
      simp only [T, hset]]
    rw [← indepSets_filter_disjoint P.G (E \ R) (A.image slotV), mul_sum, sum_filter]
    refine sum_congr rfl fun J _ => ?_
    by_cases hD : Disjoint J (A.image slotV) <;> simp [hD]
    ring
  rw [hsum_eq]
  have hTU : ∀ A ∈ PairsX.powerset, ‖T (R ∪ A.image slotV)‖ ≤ sumS := by
    intro A hA
    have hUmem : R ∪ A.image slotV ∈ (X \ Y).powerset := by
      rw [mem_powerset]
      refine union_subset hR ?_
      intro v hv
      obtain ⟨p, hpA, rfl⟩ := mem_image.1 hv
      exact (hslotV p (mem_powerset.1 hA hpA)).2
    have hqge : (1 : ℝ) ≤ ‖((qd d)⁻¹ : ℂ) ^ (R ∪ A.image slotV).card‖ := by
      rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (qd_pos hd)]
      exact one_le_pow₀ (one_le_inv_qd hd)
    have hle1 : ‖T (R ∪ A.image slotV)‖ ≤
        ‖((qd d)⁻¹ : ℂ) ^ (R ∪ A.image slotV).card * T (R ∪ A.image slotV)‖ := by
      rw [norm_mul]
      calc ‖T (R ∪ A.image slotV)‖ = 1 * ‖T (R ∪ A.image slotV)‖ := (one_mul _).symm
        _ ≤ ‖((qd d)⁻¹ : ℂ) ^ (R ∪ A.image slotV).card‖ * ‖T (R ∪ A.image slotV)‖ :=
            mul_le_mul_of_nonneg_right hqge (norm_nonneg _)
    exact hle1.trans (single_le_sum (f := fun U => ‖((qd d)⁻¹ : ℂ) ^ U.card * T U‖)
      (fun _ _ => norm_nonneg _) hUmem)
  have hcoef : ∑ A ∈ PairsX.powerset,
      ‖(∏ p ∈ A, lab p.1 p.2 / (qd d : ℂ)) * ∏ p ∈ PairsX \ A, (1 - lab p.1 p.2)‖ ≤
      (13 : ℝ) ^ PairsX.card := by
    have heq : ∑ A ∈ PairsX.powerset,
        ‖(∏ p ∈ A, lab p.1 p.2 / (qd d : ℂ)) * ∏ p ∈ PairsX \ A, (1 - lab p.1 p.2)‖ =
        ∏ p ∈ PairsX, (‖lab p.1 p.2 / (qd d : ℂ)‖ + ‖1 - lab p.1 p.2‖) := by
      rw [Finset.prod_add]
      refine sum_congr rfl fun A _ => ?_
      rw [norm_mul, norm_prod, norm_prod]
    rw [heq]
    calc ∏ p ∈ PairsX, (‖lab p.1 p.2 / (qd d : ℂ)‖ + ‖1 - lab p.1 p.2‖)
        ≤ ∏ _p ∈ PairsX, (13 : ℝ) :=
          prod_le_prod₀ (fun p _ => by positivity) (fun p _ => norm_div_qd_add_one_sub_le hd (hlab p.1 p.2))
      _ = (13 : ℝ) ^ PairsX.card := prod_const _
  calc ‖∑ A ∈ PairsX.powerset,
        ((∏ p ∈ A, lab p.1 p.2 / (qd d : ℂ)) * ∏ p ∈ PairsX \ A, (1 - lab p.1 p.2)) *
          T (R ∪ A.image slotV)‖
      ≤ ∑ A ∈ PairsX.powerset,
          ‖((∏ p ∈ A, lab p.1 p.2 / (qd d : ℂ)) * ∏ p ∈ PairsX \ A, (1 - lab p.1 p.2)) *
            T (R ∪ A.image slotV)‖ := norm_sum_le _ _
    _ ≤ ∑ A ∈ PairsX.powerset,
          ‖(∏ p ∈ A, lab p.1 p.2 / (qd d : ℂ)) * ∏ p ∈ PairsX \ A, (1 - lab p.1 p.2)‖ * sumS := by
        refine sum_le_sum fun A hA => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hTU A hA) (norm_nonneg _)
    _ = (∑ A ∈ PairsX.powerset,
          ‖(∏ p ∈ A, lab p.1 p.2 / (qd d : ℂ)) * ∏ p ∈ PairsX \ A, (1 - lab p.1 p.2)‖) * sumS := by
        rw [sum_mul]
    _ ≤ (13 : ℝ) ^ PairsX.card * sumS :=
        mul_le_mul_of_nonneg_right hcoef (sum_nonneg fun _ _ => norm_nonneg _)

/-! ## §7. Main theorem -/

/-- **[EXC]** (`CritFPTAS/SCInterpNodes.lean:38`, `proof/interpolation.md:91,95,136`). -/
theorem exc_bound_proof : ExcStmt d := by
  set B : ℝ := max 13 (1 + lamc d) with hBdef
  have hB13 : (13 : ℝ) ≤ B := le_max_left _ _
  have hBlam : 1 + lamc d ≤ B := le_max_right _ _
  have hBpos : 0 < B := by linarith
  have hBge1 : 1 ≤ B := by linarith
  have hqB : (qd d)⁻¹ ≤ B := (inv_qd_le_two hd).trans (by linarith)
  refine ⟨Real.log B, Real.log_nonneg hBge1, ?_⟩
  intro V _ _ P Dp rb bexp hDp t w hw Y hY
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨bs, hbs, _, _, _⟩ := P.live_bare w st hst
  obtain ⟨hvis, hcur, hsub, hbare, hvis_eq, hcur_nmem⟩ := bareRun_facts P w bs hbs
  set l := SCGreen.barePath P w
  set X := SCForest.exX P l
  set E := SCClkRows.extV P l
  set Pdep := (univ : Finset (Fin t)).image (pivAt P w)
  set vt := termV P w
  set M : ℕ := nExc P w + (ordRoots P w \ Y).card
  set pref : ℝ := P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t / Z P.G (lamc d) P.S
  have hterm : vt = bs.cur := by unfold vt termV; rw [hbs]
  have hY_X : Y ⊆ X := hY.trans (ordRoots_subset P w)
  have hpref0 : 0 ≤ pref := by
    have hU : 0 ≤ P.dampU Dp rb bexp t w :=
      le_trans (Real.rpow_nonneg (by norm_num) _) (P.dampU_bounds Dp hDp rb bexp w hw).1
    have hq0 : 0 ≤ (qd d)⁻¹ ^ t := pow_nonneg (inv_nonneg.2 (qd_pos hd).le) t
    have hZ0 : 0 < Z P.G (lamc d) P.S := Z_pos (lamc_pos hd).le P.S
    exact div_nonneg (mul_nonneg hU hq0) hZ0.le
  have hK0 : 0 ≤ Kext P Dp rb bexp w := by
    have hU : 0 ≤ P.dampU Dp rb bexp t w :=
      le_trans (Real.rpow_nonneg (by norm_num) _) (P.dampU_bounds Dp hDp rb bexp w hw).1
    have hq0 : 0 ≤ (qd d)⁻¹ ^ t := pow_nonneg (inv_nonneg.2 (qd_pos hd).le) t
    have hZ1 : 0 < Z P.G (lamc d) E := Z_pos (lamc_pos hd).le E
    have hZ2 : 0 < Z P.G (lamc d) P.S := Z_pos (lamc_pos hd).le P.S
    unfold Kext
    exact mul_nonneg (mul_nonneg hU hq0) (div_nonneg hZ1.le hZ2.le)
  have hexp_eq : Real.exp (Real.log B * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) =
      B ^ (1 + M) := by
    have hcast : (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ)) = ((1 + M : ℕ) : ℝ) := by
      simp [M]; ring
    rw [hcast, mul_comm, Real.exp_nat_mul, Real.exp_log hBpos]
  have hvt_mem : vt ∈ P.S \ Pdep :=
    mem_sdiff.2 ⟨hterm ▸ hsub hcur, hterm ▸ hcur_nmem⟩
  have herase_vt : (P.S \ Pdep).erase vt = E := by
    ext x
    simp only [E, SCClkRows.extV, mem_erase, mem_sdiff, ← hvis, hvis_eq, mem_insert, ← hterm]
    tauto
  set Nt : Finset V := E.filter (fun x => P.G.Adj vt x)
  have hdelN_vt : delN P.G (P.S \ Pdep) vt = E \ Nt := by
    unfold delN
    rw [herase_vt]
    ext x
    simp only [Nt, mem_filter, mem_sdiff]
    tauto
  have hNt_sub : Nt ⊆ X \ Y := by
    have h1 := termNbrs_subset_exX_sdiff_ordRoots P hbs
    exact h1.trans (sdiff_subset_sdiff Subset.rfl hY)
  set Pairs := allSidePairs w
  set PairsY := Pairs.filter (fun p => ∃ i ∈ Y, slotAt P w p.1 p.2 = some i)
  set PairsExc := Pairs \ PairsY
  set PairsX := PairsExc.filter (fun p => ∃ v ∈ E, slotAt P w p.1 p.2 = some v)
  set PairsConst := PairsExc \ PairsX
  have hPY_sub : PairsY ⊆ Pairs := filter_subset _ _
  have hPX_sub : PairsX ⊆ PairsExc := filter_subset _ _
  have hPairsExc_card : PairsExc.card ≤ M := card_pairsExc_le P w Y
  have hXY_card : (X \ Y).card ≤ M := card_exX_sdiff_le P w Y
  have hPX_spec : ∀ p ∈ PairsX, ∃ v ∈ X \ Y, slotAt P w p.1 p.2 = some v := by
    intro p hp
    obtain ⟨hpE, v, hvE, hslot⟩ := mem_filter.1 hp
    have hvX : v ∈ X := slotAt_mem_exX P hbs hslot hvE
    have hvY : v ∉ Y := fun hc => (mem_sdiff.1 hpE).2 (mem_filter.2 ⟨(mem_sdiff.1 hpE).1, v, hc, hslot⟩)
    exact ⟨v, mem_sdiff.2 ⟨hvX, hvY⟩, hslot⟩
  constructor
  · -- Part (a): complex upper bound
    intro lab u hlab hmatch
    rw [Hlab_eq_pref_mul hd P Dp rb bexp w hbs lab]
    set FY : Finset V → ℂ := fun J => ∏ i ∈ Y, (1 + u i * ((Xsp (d := d) J (some i) : ℝ) : ℂ))
    set sumS : ℝ := ∑ U ∈ (X \ Y).powerset,
      ‖((qd d)⁻¹ : ℂ) ^ U.card *
        ∑ J ∈ indepSets P.G (E \ U), ((lamc d ^ J.card : ℝ) : ℂ) * FY J‖
    have hrhs : Kext P Dp rb bexp w *
        ∑ U ∈ (X \ Y).powerset, ‖labFC P l (pinGlue Y u U)‖ = pref * sumS := by
      rw [mul_sum]
      rw [show pref * sumS = ∑ U ∈ (X \ Y).powerset,
          pref * ‖((qd d)⁻¹ : ℂ) ^ U.card *
            ∑ J ∈ indepSets P.G (E \ U), ((lamc d ^ J.card : ℝ) : ℂ) * FY J‖ by
        rw [mul_sum]]
      refine sum_congr rfl fun U hU => ?_
      have h1 := Kext_mul_labFC_pinGlue hd P Dp rb bexp w hY_X (mem_powerset.1 hU) u
      calc Kext P Dp rb bexp w * ‖labFC P l (pinGlue Y u U)‖
          = ‖(Kext P Dp rb bexp w : ℂ) * labFC P l (pinGlue Y u U)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK0]
        _ = ‖(pref : ℂ) * (((qd d)⁻¹ : ℂ) ^ U.card *
              ∑ J ∈ indepSets P.G (E \ U), ((lamc d ^ J.card : ℝ) : ℂ) * FY J)‖ := by
            rw [h1]
        _ = pref * ‖((qd d)⁻¹ : ℂ) ^ U.card *
              ∑ J ∈ indepSets P.G (E \ U), ((lamc d ^ J.card : ℝ) : ℂ) * FY J‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpref0]
    rw [show P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t / Z P.G (lamc d) P.S = pref from rfl,
      mul_assoc (Real.exp _), hrhs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hpref0, mul_left_comm (Real.exp _) pref sumS]
    refine mul_le_mul_of_nonneg_left ?_ hpref0
    -- Split the sum over indepSets P.G (P.S \ Pdep) at vt
    rw [sum_indepSets_split P.G hvt_mem, herase_vt, hdelN_vt]
    -- Factor each product over Pairs into PairsY * PairsConst * PairsX
    have hfac_split : ∀ I : Finset V,
        ∏ p ∈ Pairs, (1 + lab p.1 p.2 * ((Xsp (d := d) I (slotAt P w p.1 p.2) : ℝ) : ℂ)) =
          FY I *
            (∏ p ∈ PairsConst, (1 + lab p.1 p.2 * ((Xsp (d := d) I (slotAt P w p.1 p.2) : ℝ) : ℂ))) *
            (∏ p ∈ PairsX, (1 + lab p.1 p.2 * ((Xsp (d := d) I (slotAt P w p.1 p.2) : ℝ) : ℂ))) := by
      intro I
      rw [← prod_sdiff hPY_sub, show Pairs \ PairsY = PairsExc from rfl, ← prod_sdiff hPX_sub,
        show PairsExc \ PairsX = PairsConst from rfl]
      have hYeq : ∏ p ∈ PairsY,
          (1 + lab p.1 p.2 * ((Xsp (d := d) I (slotAt P w p.1 p.2) : ℝ) : ℂ)) = FY I :=
        prod_pairsY_eq P w hY (fun k s o => 1 + lab k s * ((Xsp (d := d) I o : ℝ) : ℂ))
          (fun i => 1 + u i * ((Xsp (d := d) I (some i) : ℝ) : ℂ))
          (fun k s hs i hi hslot => by rw [hmatch k s hs i hi hslot])
      rw [hYeq]
      ring
    -- Branch 1: vt ∉ J (J ∈ indepSets P.G E)
    set c0 : Fin t × Fin d → ℂ := fun p => 1 + lab p.1 p.2 * ((((1 : ℝ) / qd d - 1 : ℝ) : ℂ))
    have hbr1_const : ∀ J ∈ indepSets P.G E, ∀ p ∈ PairsConst,
        1 + lab p.1 p.2 * ((Xsp (d := d) J (slotAt P w p.1 p.2) : ℝ) : ℂ) = c0 p := by
      intro J hJ p hp
      have hpnc : ¬ ∃ v ∈ E, slotAt P w p.1 p.2 = some v := by
        intro h
        exact (mem_sdiff.1 hp).2 (mem_filter.2 ⟨(mem_sdiff.1 hp).1, h⟩)
      have hJE : J ⊆ E := (SCClock.mem_indepSets.1 hJ).1
      cases hslot : slotAt P w p.1 p.2 with
      | none => simp [c0, Xsp, spinO]
      | some v =>
        have hvJ : v ∉ J := fun hv => hpnc ⟨v, hJE hv, hslot⟩
        simp [c0, Xsp, spinO, spinV, hvJ]
    have hbr1_eq : ∑ J ∈ indepSets P.G E, ((lamc d ^ J.card : ℝ) : ℂ) *
        ∏ p ∈ Pairs, (1 + lab p.1 p.2 * ((Xsp (d := d) J (slotAt P w p.1 p.2) : ℝ) : ℂ)) =
        (∏ p ∈ PairsConst, c0 p) *
          ∑ J ∈ indepSets P.G (E \ ∅), ((lamc d ^ J.card : ℝ) : ℂ) * FY J *
            ∏ p ∈ PairsX, (1 + lab p.1 p.2 * ((Xsp (d := d) J (slotAt P w p.1 p.2) : ℝ) : ℂ)) := by
      rw [sdiff_empty, mul_sum]
      refine sum_congr rfl fun J hJ => ?_
      rw [hfac_split J, prod_congr rfl (hbr1_const J hJ)]
      ring
    have hc0_norm : ‖∏ p ∈ PairsConst, c0 p‖ ≤ (5 : ℝ) ^ PairsConst.card := by
      rw [norm_prod]
      calc ∏ p ∈ PairsConst, ‖c0 p‖ ≤ ∏ _p ∈ PairsConst, (5 : ℝ) :=
            prod_le_prod₀ (fun _ _ => norm_nonneg _)
              (fun p _ => norm_one_add_const_xsp_le_five hd (hlab p.1 p.2))
        _ = (5 : ℝ) ^ PairsConst.card := prod_const _
    have hbr1_le : ‖∑ J ∈ indepSets P.G E, ((lamc d ^ J.card : ℝ) : ℂ) *
        ∏ p ∈ Pairs, (1 + lab p.1 p.2 * ((Xsp (d := d) J (slotAt P w p.1 p.2) : ℝ) : ℂ))‖ ≤
        (13 : ℝ) ^ PairsExc.card * sumS := by
      rw [hbr1_eq, norm_mul]
      have hbr := exc_partA_branch hd P w hbs hY lab u hlab PairsX hPX_spec ∅ (empty_subset _)
      have hcard_add : PairsConst.card + PairsX.card = PairsExc.card :=
        card_sdiff_add_card_eq_card hPX_sub
      calc ‖∏ p ∈ PairsConst, c0 p‖ *
            ‖∑ J ∈ indepSets P.G (E \ ∅), ((lamc d ^ J.card : ℝ) : ℂ) * FY J *
              ∏ p ∈ PairsX, (1 + lab p.1 p.2 * ((Xsp (d := d) J (slotAt P w p.1 p.2) : ℝ) : ℂ))‖
          ≤ (5 : ℝ) ^ PairsConst.card * ((13 : ℝ) ^ PairsX.card * sumS) :=
            mul_le_mul hc0_norm hbr (norm_nonneg _) (by positivity)
        _ ≤ (13 : ℝ) ^ PairsConst.card * ((13 : ℝ) ^ PairsX.card * sumS) := by
            have hsumS0 : 0 ≤ sumS := sum_nonneg fun _ _ => norm_nonneg _
            gcongr; norm_num
        _ = (13 : ℝ) ^ (PairsConst.card + PairsX.card) * sumS := by rw [pow_add]; ring
        _ = (13 : ℝ) ^ PairsExc.card * sumS := by rw [hcard_add]
    -- Branch 2: vt ∈ I, i.e. I = insert vt J with J ∈ indepSets P.G (E \ Nt)
    set c1 : Fin t × Fin d → ℂ := fun p =>
      if slotAt P w p.1 p.2 = some vt then 1 - lab p.1 p.2 else c0 p
    have hvt_notMem_E : vt ∉ E := by
      simp only [E, SCClkRows.extV, mem_sdiff, ← hvis, hterm]
      exact fun h => h.2 hcur
    have hbr2_const : ∀ J ∈ indepSets P.G (E \ Nt), ∀ p ∈ PairsConst,
        1 + lab p.1 p.2 * ((Xsp (d := d) (insert vt J) (slotAt P w p.1 p.2) : ℝ) : ℂ) = c1 p := by
      intro J hJ p hp
      have hpnc : ¬ ∃ v ∈ E, slotAt P w p.1 p.2 = some v := by
        intro h
        exact (mem_sdiff.1 hp).2 (mem_filter.2 ⟨(mem_sdiff.1 hp).1, h⟩)
      have hJE : J ⊆ E := (SCClock.mem_indepSets.1 hJ).1.trans sdiff_subset
      unfold c1
      cases hslot : slotAt P w p.1 p.2 with
      | none => simp [c0, Xsp, spinO]
      | some v =>
        by_cases hvv : v = vt
        · subst hvv
          simp [Xsp, spinO, spinV]
          ring
        · have hvJ : v ∉ insert vt J := by
            simp only [mem_insert, not_or]
            exact ⟨hvv, fun hv => hpnc ⟨v, hJE hv, hslot⟩⟩
          simp [hvv, c0, Xsp, spinO, spinV, hvJ]
    have hFY_ins : ∀ J : Finset V, FY (insert vt J) = FY J := by
      intro J
      refine prod_congr rfl fun i hi => ?_
      have hne : i ≠ vt := fun h => hvt_notMem_E (h ▸ exX_subset_extV P l (hY_X hi))
      simp [Xsp, spinO, spinV, hne]
    have hPX_ins : ∀ J : Finset V,
        ∏ p ∈ PairsX, (1 + lab p.1 p.2 * ((Xsp (d := d) (insert vt J) (slotAt P w p.1 p.2) : ℝ) : ℂ)) =
        ∏ p ∈ PairsX, (1 + lab p.1 p.2 * ((Xsp (d := d) J (slotAt P w p.1 p.2) : ℝ) : ℂ)) := by
      intro J
      refine prod_congr rfl fun p hp => ?_
      obtain ⟨v, hvE, hslot⟩ := (mem_filter.1 hp).2
      have hne : v ≠ vt := fun h => hvt_notMem_E (h ▸ hvE)
      simp [hslot, Xsp, spinO, spinV, hne]
    have hbr2_eq : ∑ J ∈ indepSets P.G (E \ Nt), ((lamc d ^ (insert vt J).card : ℝ) : ℂ) *
        ∏ p ∈ Pairs, (1 + lab p.1 p.2 * ((Xsp (d := d) (insert vt J) (slotAt P w p.1 p.2) : ℝ) : ℂ)) =
        ((lamc d : ℂ) * ∏ p ∈ PairsConst, c1 p) *
          ∑ J ∈ indepSets P.G (E \ Nt), ((lamc d ^ J.card : ℝ) : ℂ) * FY J *
            ∏ p ∈ PairsX, (1 + lab p.1 p.2 * ((Xsp (d := d) J (slotAt P w p.1 p.2) : ℝ) : ℂ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun J hJ => ?_
      have hvtJ : vt ∉ J := fun h => hvt_notMem_E ((SCClock.mem_indepSets.1 hJ).1.trans sdiff_subset h)
      rw [card_insert_of_notMem hvtJ, pow_succ', hfac_split (insert vt J), hFY_ins J,
        hPX_ins J, prod_congr rfl (hbr2_const J hJ)]
      push_cast
      ring
    have hc1_norm : ‖∏ p ∈ PairsConst, c1 p‖ ≤ (5 : ℝ) ^ PairsConst.card := by
      rw [norm_prod]
      calc ∏ p ∈ PairsConst, ‖c1 p‖ ≤ ∏ _p ∈ PairsConst, (5 : ℝ) :=
            prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => by
              unfold c1
              split_ifs
              · exact norm_one_sub_le_five (hlab p.1 p.2)
              · exact norm_one_add_const_xsp_le_five hd (hlab p.1 p.2)
        _ = (5 : ℝ) ^ PairsConst.card := prod_const _
    have hbr2_le : ‖∑ J ∈ indepSets P.G (E \ Nt), ((lamc d ^ (insert vt J).card : ℝ) : ℂ) *
        ∏ p ∈ Pairs, (1 + lab p.1 p.2 * ((Xsp (d := d) (insert vt J) (slotAt P w p.1 p.2) : ℝ) : ℂ))‖ ≤
        lamc d * (13 : ℝ) ^ PairsExc.card * sumS := by
      rw [hbr2_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lamc_pos hd)]
      have hbr := exc_partA_branch hd P w hbs hY lab u hlab PairsX hPX_spec Nt hNt_sub
      have hcard_add : PairsConst.card + PairsX.card = PairsExc.card :=
        card_sdiff_add_card_eq_card hPX_sub
      calc lamc d * ‖∏ p ∈ PairsConst, c1 p‖ *
            ‖∑ J ∈ indepSets P.G (E \ Nt), ((lamc d ^ J.card : ℝ) : ℂ) * FY J *
              ∏ p ∈ PairsX, (1 + lab p.1 p.2 * ((Xsp (d := d) J (slotAt P w p.1 p.2) : ℝ) : ℂ))‖
          ≤ lamc d * (5 : ℝ) ^ PairsConst.card * ((13 : ℝ) ^ PairsX.card * sumS) := by
            have hlam0 : 0 ≤ lamc d := (lamc_pos hd).le
            have h1 : lamc d * ‖∏ p ∈ PairsConst, c1 p‖ ≤ lamc d * (5 : ℝ) ^ PairsConst.card :=
              mul_le_mul_of_nonneg_left hc1_norm hlam0
            exact mul_le_mul h1 hbr (norm_nonneg _) (by positivity)
        _ ≤ lamc d * (13 : ℝ) ^ PairsConst.card * ((13 : ℝ) ^ PairsX.card * sumS) := by
            have hlam0 : 0 ≤ lamc d := (lamc_pos hd).le
            have hsumS0 : 0 ≤ sumS := sum_nonneg fun _ _ => norm_nonneg _
            gcongr; norm_num
        _ = lamc d * (13 : ℝ) ^ (PairsConst.card + PairsX.card) * sumS := by rw [pow_add]; ring
        _ = lamc d * (13 : ℝ) ^ PairsExc.card * sumS := by rw [hcard_add]
    have hsumS0 : 0 ≤ sumS := sum_nonneg fun _ _ => norm_nonneg _
    calc ‖(∑ J ∈ indepSets P.G E, ((lamc d ^ J.card : ℝ) : ℂ) *
            ∏ p ∈ Pairs, (1 + lab p.1 p.2 * ((Xsp (d := d) J (slotAt P w p.1 p.2) : ℝ) : ℂ))) +
          (∑ J ∈ indepSets P.G (E \ Nt), ((lamc d ^ (insert vt J).card : ℝ) : ℂ) *
            ∏ p ∈ Pairs, (1 + lab p.1 p.2 * ((Xsp (d := d) (insert vt J) (slotAt P w p.1 p.2) : ℝ) : ℂ)))‖
        ≤ (13 : ℝ) ^ PairsExc.card * sumS + lamc d * (13 : ℝ) ^ PairsExc.card * sumS :=
          (norm_add_le _ _).trans (add_le_add hbr1_le hbr2_le)
      _ = (1 + lamc d) * (13 : ℝ) ^ PairsExc.card * sumS := by ring
      _ ≤ B * B ^ M * sumS := by
          have h13M : (13 : ℝ) ^ PairsExc.card ≤ B ^ M := by
            calc (13 : ℝ) ^ PairsExc.card ≤ (13 : ℝ) ^ M :=
                  pow_le_pow_right₀ (by norm_num) hPairsExc_card
              _ ≤ B ^ M := pow_le_pow_left₀ (by norm_num) hB13 M
          have hprod : (1 + lamc d) * (13 : ℝ) ^ PairsExc.card ≤ B * B ^ M :=
            mul_le_mul hBlam h13M (by positivity) hBpos.le
          exact mul_le_mul_of_nonneg_right hprod hsumS0
      _ = Real.exp (Real.log B * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) * sumS := by
          rw [hexp_eq, pow_add B 1 M, pow_one]
  · -- Part (b): real lower bound
    intro lab u hlab hu hmatch U hU
    rw [Kext_mul_labF_pinGlue hd P Dp rb bexp w hY_X hU u,
      Hlab_eq_pref_mul hd P Dp rb bexp w hbs (fun k s => (lab k s : ℂ))]
    set Hsum : ℝ := ∑ I ∈ indepSets P.G (P.S \ Pdep), lamc d ^ I.card *
      ∏ p ∈ Pairs, (1 + lab p.1 p.2 * Xsp (d := d) I (slotAt P w p.1 p.2))
    have hHcast : (∑ I ∈ indepSets P.G (P.S \ Pdep), ((lamc d ^ I.card : ℝ) : ℂ) *
        ∏ p ∈ Pairs, (1 + (lab p.1 p.2 : ℂ) * ((Xsp (d := d) I (slotAt P w p.1 p.2) : ℝ) : ℂ))) =
        (Hsum : ℂ) := by
      simp only [Hsum]
      push_cast
      rfl
    have hHsum0 : 0 ≤ Hsum :=
      sum_nonneg fun I _ => mul_nonneg (pow_nonneg (lamc_pos hd).le _)
        (prod_nonneg fun p _ => one_add_mul_xsp_nonneg hd I _ (hlab p.1 p.2).1 (hlab p.1 p.2).2)
    rw [show P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t / Z P.G (lamc d) P.S = pref from rfl,
      hHcast, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hpref0, abs_of_nonneg hHsum0, mul_left_comm (Real.exp _) pref Hsum]
    refine mul_le_mul_of_nonneg_left ?_ hpref0
    set FYR : Finset V → ℝ := fun J => ∏ i ∈ Y, (1 + u i * Xsp (d := d) J (some i))
    have hFYR0 : ∀ J, 0 ≤ FYR J := fun J =>
      prod_nonneg fun i hi => one_add_mul_xsp_nonneg hd J (some i) (hu i hi).1 (hu i hi).2
    -- Step 1: lower bound Hsum by restricting to indepSets P.G (E \ (X \ Y))
    have hsub_ind : indepSets P.G (E \ (X \ Y)) ⊆ indepSets P.G (P.S \ Pdep) := by
      intro J hJ
      rw [SCClock.mem_indepSets] at hJ ⊢
      refine ⟨hJ.1.trans (sdiff_subset.trans ?_), hJ.2⟩
      rw [← herase_vt]
      exact erase_subset _ _
    have hExc_ge1 : ∀ J ∈ indepSets P.G (E \ (X \ Y)),
        1 ≤ ∏ p ∈ PairsExc, (1 + lab p.1 p.2 * Xsp (d := d) J (slotAt P w p.1 p.2)) := by
      intro J hJ
      have hJsub : J ⊆ E \ (X \ Y) := (SCClock.mem_indepSets.1 hJ).1
      refine Finset.one_le_prod₀ fun p hp => ?_
      refine one_le_one_add_mul_xsp_of_spinO_zero hd J _ ?_ (hlab p.1 p.2).1
      cases hslot : slotAt P w p.1 p.2 with
      | none => simp [spinO]
      | some v =>
        unfold spinO spinV
        suffices hvJ : v ∉ J by simp [hvJ]
        intro hvJ
        have hv1 : v ∈ E ∧ v ∉ X \ Y := mem_sdiff.1 (hJsub hvJ)
        have hvX : v ∈ X := slotAt_mem_exX P hbs hslot hv1.1
        have hvY : v ∈ Y := by
          by_contra hc
          exact hv1.2 (mem_sdiff.2 ⟨hvX, hc⟩)
        exact (mem_sdiff.1 hp).2 (mem_filter.2 ⟨(mem_sdiff.1 hp).1, v, hvY, hslot⟩)
    have hH_ge : ∑ J ∈ indepSets P.G (E \ (X \ Y)), lamc d ^ J.card * FYR J ≤ Hsum := by
      have hle1 : ∑ J ∈ indepSets P.G (E \ (X \ Y)), lamc d ^ J.card *
          ∏ p ∈ Pairs, (1 + lab p.1 p.2 * Xsp (d := d) J (slotAt P w p.1 p.2)) ≤ Hsum :=
        sum_le_sum_of_subset_of_nonneg hsub_ind fun I _ _ =>
          mul_nonneg (pow_nonneg (lamc_pos hd).le _)
            (prod_nonneg fun p _ => one_add_mul_xsp_nonneg hd I _ (hlab p.1 p.2).1 (hlab p.1 p.2).2)
      refine le_trans ?_ hle1
      refine sum_le_sum fun J hJ => ?_
      rw [← prod_sdiff hPY_sub, show Pairs \ PairsY = PairsExc from rfl]
      have hYeq : ∏ p ∈ PairsY, (1 + lab p.1 p.2 * Xsp (d := d) J (slotAt P w p.1 p.2)) = FYR J :=
        prod_pairsY_eq P w hY (fun k s o => 1 + lab k s * Xsp (d := d) J o)
          (fun i => 1 + u i * Xsp (d := d) J (some i))
          (fun k s hs i hi hslot => by rw [hmatch k s hs i hi hslot])
      rw [hYeq]
      have h1 := hExc_ge1 J hJ
      have hnn : 0 ≤ lamc d ^ J.card * FYR J := mul_nonneg (pow_nonneg (lamc_pos hd).le _) (hFYR0 J)
      calc lamc d ^ J.card * FYR J = lamc d ^ J.card * FYR J * 1 := (mul_one _).symm
        _ ≤ lamc d ^ J.card * FYR J *
              ∏ p ∈ PairsExc, (1 + lab p.1 p.2 * Xsp (d := d) J (slotAt P w p.1 p.2)) :=
            mul_le_mul_of_nonneg_left h1 hnn
        _ = lamc d ^ J.card *
              ((∏ p ∈ PairsExc, (1 + lab p.1 p.2 * Xsp (d := d) J (slotAt P w p.1 p.2))) *
                FYR J) := by ring
    -- Step 2: upper bound T(U) by (1 + lamc d)^|(X \ Y) \ U| * T(X \ Y)
    have hTU_le : ∑ J ∈ indepSets P.G (E \ U), lamc d ^ J.card * FYR J ≤
        (1 + lamc d) ^ ((X \ Y) \ U).card *
          ∑ J ∈ indepSets P.G (E \ (X \ Y)), lamc d ^ J.card * FYR J := by
      have hset : (E \ U) \ ((X \ Y) \ U) = E \ (X \ Y) := by
        ext x
        simp only [mem_sdiff]
        constructor
        · rintro ⟨⟨hxE, hxU⟩, h2⟩
          exact ⟨hxE, fun hxXY => h2 ⟨hxXY, hxU⟩⟩
        · rintro ⟨hxE, hxXY⟩
          exact ⟨⟨hxE, fun hxU => hxXY (mem_sdiff.1 (hU hxU))⟩, fun h => hxXY h.1⟩
      rw [← hset]
      refine sum_indepSets_sdiff_le P.G (lamc_pos hd).le (E \ U) ((X \ Y) \ U) FYR hFYR0 ?_
      intro v hv J
      have hvY : v ∉ Y := (mem_sdiff.1 (mem_sdiff.1 hv).1).2
      refine prod_congr rfl fun i hi => ?_
      have hne : i ≠ v := fun h => hvY (h ▸ hi)
      simp [Xsp, spinO, spinV, hne]
    -- Step 3: combine factors
    have hcard_sum : U.card + ((X \ Y) \ U).card = (X \ Y).card := by
      rw [add_comm]
      exact card_sdiff_add_card_eq_card hU
    have hfac_le : (qd d)⁻¹ ^ U.card * (1 + lamc d) ^ ((X \ Y) \ U).card ≤ B ^ (1 + M) := by
      calc (qd d)⁻¹ ^ U.card * (1 + lamc d) ^ ((X \ Y) \ U).card
          ≤ B ^ U.card * B ^ ((X \ Y) \ U).card :=
            mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 (qd_pos hd).le) hqB _)
              (pow_le_pow_left₀ (by linarith [lamc_pos hd]) hBlam _)
              (pow_nonneg (by linarith [lamc_pos hd]) _) (pow_nonneg hBpos.le _)
        _ = B ^ (U.card + ((X \ Y) \ U).card) := (pow_add B _ _).symm
        _ = B ^ (X \ Y).card := by rw [hcard_sum]
        _ ≤ B ^ (1 + M) := pow_le_pow_right₀ hBge1 (by omega)
    have hTE0 : 0 ≤ ∑ J ∈ indepSets P.G (E \ (X \ Y)), lamc d ^ J.card * FYR J :=
      sum_nonneg fun J _ => mul_nonneg (pow_nonneg (lamc_pos hd).le _) (hFYR0 J)
    calc (qd d)⁻¹ ^ U.card * ∑ J ∈ indepSets P.G (E \ U), lamc d ^ J.card * FYR J
        ≤ (qd d)⁻¹ ^ U.card * ((1 + lamc d) ^ ((X \ Y) \ U).card *
            ∑ J ∈ indepSets P.G (E \ (X \ Y)), lamc d ^ J.card * FYR J) :=
          mul_le_mul_of_nonneg_left hTU_le (pow_nonneg (inv_nonneg.2 (qd_pos hd).le) _)
      _ = ((qd d)⁻¹ ^ U.card * (1 + lamc d) ^ ((X \ Y) \ U).card) *
            ∑ J ∈ indepSets P.G (E \ (X \ Y)), lamc d ^ J.card * FYR J := by ring
      _ ≤ B ^ (1 + M) * ∑ J ∈ indepSets P.G (E \ (X \ Y)), lamc d ^ J.card * FYR J :=
          mul_le_mul_of_nonneg_right hfac_le hTE0
      _ ≤ B ^ (1 + M) * Hsum := mul_le_mul_of_nonneg_left hH_ge (pow_nonneg hBpos.le _)
      _ = Real.exp (Real.log B * (1 + (nExc P w : ℝ) + ((ordRoots P w \ Y).card : ℝ))) * Hsum := by
          rw [hexp_eq]

end N
end SCInterp
end CritFPTAS
