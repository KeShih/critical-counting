import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P12
import CritFPTAS.CA1V2_P12_alt_codex_Fixed
/-! The local arm and side estimates adapt P12_alt_agy_Layer and P12_alt_kimi_Initial. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P12.altCodex
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words ConcreteCA1.L D3
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d t g : ℕ}

private def armBound (s : Source d t) (k : Fin t) : ℝ :=
  match s.transition k with
  | none => 1
  | some 0 => 1 / qd d
  | some 1 => p0 d / qd d
  | some (r + 2) => if r < k.val then (1 / (d : ℝ)) ^ (k.val - r) / qd d else 0

private def sideChoiceBound (d : ℕ) (c : D2.SideChoice) : ℝ :=
  if D2.selected c then
    (if c.1 then p0 d else 1) * (if c.2.isSome then (1 - p0 d)⁻¹ else 1) / qd d
  else 1

private def sideRowBound (v : D2.Row d) : ℝ :=
  ∏ j : Fin (d - 1), sideChoiceBound d (v j)

private def spanInitBound (s : Source d t) (lo hi : ℕ) : ℝ :=
  ∏ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc lo hi),
    armBound s k * sideRowBound (D2.row s k)

private theorem armBound_nonneg (hd : 2 ≤ d) (s : Source d t) (k : Fin t) :
    0 ≤ armBound s k := by
  have hq := (qd_pos hd).le
  have hp0 : 0 ≤ p0 d := (p0_pos d).le
  unfold armBound
  rcases s.transition k with _ | (_ | _ | r)
  · exact zero_le_one
  · positivity
  · positivity
  · simp only; split <;> positivity

private theorem sideChoiceBound_nonneg (hd : 2 ≤ d) (c : D2.SideChoice) :
    0 ≤ sideChoiceBound d c := by
  have hq := (qd_pos hd).le
  have hp0 := (p0_pos d).le
  have hp1 : 0 ≤ 1 - p0 d := by linarith [p0_lt_one (d := d) (by omega)]
  unfold sideChoiceBound
  split_ifs <;> positivity

private theorem sideRowBound_nonneg (hd : 2 ≤ d) (v : D2.Row d) :
    0 ≤ sideRowBound v :=
  prod_nonneg fun j _ => sideChoiceBound_nonneg hd (v j)

private theorem armWeight_le (hd : 2 ≤ d) (s : Source d t) (ys : List (ℕ × FM))
    {σ : Spins d} (hσ : UnitSpins σ) (k : Fin t) :
    |armWeight s ys σ k| ≤ armBound s k := by
  have hq := qd_pos hd
  have hp0 := p0_pos d
  have hp1 := p0_lt_one (d := d) (by omega)
  have hf : |fPiv d (σ.a k.val) (σ.a (k.val + 1))| ≤ 1 :=
    y_le hd (hσ.1 k.val) (hσ.1 (k.val + 1))
  have harmVal : ∀ j, |D2.armVal d σ.a k.val j| / qd d ≤
      match j with
      | 0 => 1 / qd d
      | 1 => p0 d / qd d
      | r + 2 => if r < k.val then (1 / (d : ℝ)) ^ (k.val - r) / qd d else 0 := by
    intro j
    rcases j with _ | _ | r
    · simp [D2.armVal]
    · simp [D2.armVal, abs_of_pos hp0]
    · simp only [D2.armVal]
      split_ifs with hr
      · rw [abs_mul, abs_pow, abs_neg]
        have hpd : |pd d| = 1 / (d : ℝ) := by unfold pd; rw [abs_of_nonneg (by positivity)]
        have ha : |σ.a r - p0 d| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hσ.1 r).1], by linarith [(hσ.1 r).2]⟩
        rw [hpd]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) ha) hq.le
      · simp
  have hn := armBound_nonneg hd s k
  unfold armBound at hn
  unfold armWeight armBound
  split
  · cases htr : s.transition k with
    | none => simp
    | some j =>
      rw [htr] at hn
      simp only
      split
      · rw [abs_div, abs_of_pos hq]
        have ht := harmVal j
        rcases j with _|_|r <;> exact ht
      · rw [abs_zero]
        exact hn
  · cases htr : s.transition k with
    | none => simp [D2.transitionVal]
    | some j =>
      rw [htr] at hn
      rw [D2.transitionVal]
      split
      · rw [abs_div, abs_mul, abs_of_pos hq]
        have ht := (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg _) hf) hq.le).trans (harmVal j)
        rcases j with _|_|r <;> exact ht
      · rw [abs_zero]
        exact hn
private theorem sideProduct_le (hd : 2 ≤ d) (s : Source d t) (xs : List (Side d))
    {σ : Spins d} (hσ : UnitSpins σ) (k : Fin t)
    (hxs : ∀ x ∈ xs, x.piv = k.val → D2.selected (D2.row s k x.lab) = true) :
    |D9.sideProduct s xs σ k| ≤ sideRowBound (D2.row s k) := by
  have hq := qd_pos hd
  have hp0 := (p0_pos d).le
  have hp1 : 0 ≤ 1 - p0 d := by linarith [p0_lt_one (d := d) (by omega)]
  unfold D9.sideProduct sideRowBound
  rw [Finset.abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
  split_ifs with hm
  · have hsel := hxs ⟨k.val, j⟩ hm rfl
    simp only [sideScalar, sideChoiceBound, hsel, ↓reduceIte]
    rw [abs_of_nonneg (by split_ifs <;> positivity)]
  · unfold D2.sideVal sideChoiceBound
    by_cases hsel : D2.selected (D2.row s k j) = true <;> simp only [hsel,↓reduceIte]
    · have hy : |yInc d (σ.a k.val) (σ.z k.val j)| ≤ 1 := y_le hd (hσ.1 k.val) (hσ.2 k.val j)
      have hfac : 0 ≤ (if (D2.row s k j).1 then p0 d else 1) *
          (if (D2.row s k j).2.isSome then (1 - p0 d)⁻¹ else 1) := by
        split_ifs <;> positivity
      rw [abs_mul, abs_of_nonneg hfac, abs_div, abs_of_pos hq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hfac hy) hq.le
    · simp

private theorem spinTable_freeWord_le (hd : 2 ≤ d) (R : ℕ) (s : Source d t) (a : D2.Span)
    (ha0 : a.1 ≠ 0) :
    let w := D2.freeWord R s a
    Bounded (D9.spinTable s (w.s, w.e) (keptSides w.st) (keptForward w.st))
      (spanInitBound s w.s w.e) := by
  intro w σ hσ
  have hxs : ∀ x ∈ keptSides w.st, ∀ k : Fin t, x.piv = k.val →
      D2.selected (D2.row s k x.lab) = true := by
    intro x hx k hkx
    change x ∈ keptSides (D2.lastState s a.2) at hx
    unfold D2.lastState at hx
    split at hx
    · rename_i hlt
      dsimp only at hx
      split at hx
      · rename_i hj
        simp only [keptSides, List.mem_singleton] at hx
        subst x
        have hk : k = ⟨a.2, hlt⟩ := Fin.ext hkx.symm
        subst k
        exact (mem_filter.mp (min'_mem _ hj)).2
      · simp [keptSides] at hx
    · simp [keptSides] at hx
  unfold D9.spinTable spanInitBound
  have ha0' : w.s ≠ 0 := ha0
  simp only [ha0', ↓reduceIte, one_mul, abs_mul, Finset.abs_prod, prod_mul_distrib]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => abs_nonneg _)
    (prod_nonneg fun _ _ => armBound_nonneg hd s _)
  · exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => armWeight_le hd s _ hσ k
  · exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ =>
      sideProduct_le hd s _ hσ k (fun x hx hk => hxs x hx k hk)


private theorem pivotBounds (hd : 2 ≤ d) :
    p0 d ≤ 1/3 ∧ 1/2 ≤ qd d ∧ 0 ≤ pd d ∧ pd d ≤ 1/2 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  unfold p0 qd pd
  rw [div_le_div_iff₀ (by linarith : 0 < (d:ℝ)+1) (by norm_num),
    le_div_iff₀ hd0,div_le_div_iff₀ hd0 (by norm_num)]
  exact ⟨by linarith,by linarith,by positivity,by linarith⟩

private theorem sideChoice_cap (hd : 2 ≤ d) (c : D2.SideChoice) :
    sideChoiceBound d c ≤ (if c.2 = some false then 3 else 1) *
      (if c.2 = some true then 3 else 1) := by
  have hq := qd_pos hd
  have hp := p0_pos d
  obtain ⟨hp',hq',_⟩ := pivotBounds hd
  have hi : (1-p0 d)⁻¹ ≤ 3/2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hi0 : 0 ≤ (1-p0 d)⁻¹ := inv_nonneg.mpr (by linarith)
  rcases c with ⟨_ | _,_ | (_ | _)⟩ <;>
    simp [sideChoiceBound,D2.selected,div_le_iff₀ hq] <;> nlinarith

private theorem side_cap (hd : 2 ≤ d) (v : D2.Row d) :
    sideRowBound v ≤ 3 ^ (D2.axisLabels v false).card * 3 ^ (D2.axisLabels v true).card := by
  have ht := prod_le_prod₀ (s:=univ) (fun j _ => sideChoiceBound_nonneg hd (v j))
    (fun j _ => sideChoice_cap hd (v j))
  rw [prod_mul_distrib,← prod_filter,← prod_filter,prod_const,prod_const] at ht
  exact ht

private theorem arm_cap (hd : 2 ≤ d) (s : Source d t) (k : Fin t) :
    armBound s k ≤ if s.transition k = some 0 then 3 else 1 := by
  obtain ⟨hp,hq,hd0,hd1⟩ := pivotBounds hd
  have hq' := qd_pos hd
  unfold armBound
  rcases h : s.transition k with _ | (_ | _ | r)
  · simp
  · simp only [↓reduceIte,div_le_iff₀ hq']; linarith
  · simp [div_le_iff₀ hq']; linarith
  · simp only [Option.some.injEq,Nat.succ_ne_zero,↓reduceIte]
    split
    · rename_i hr
      rw [div_le_one hq']
      exact (pow_le_of_le_one hd0 (by linarith) (by omega : k.val-r ≠ 0)).trans
        (hd1.trans hq)
    · exact zero_le_one

open P3 P3.Cut
variable {R : ℕ} {s : Source d t}

private theorem transitions_le (hr : 1 ≤ R) (hs : s ∈ D2.sources d t) (z : D2.Span) :
    ((univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2).filter fun k =>
      s.transition k = some 0).card ≤ ((D2.raw R s).filter fun q => q-R ∈ Icc z.1 z.2).card := by
  apply card_le_card_of_injOn (fun k : Fin t => k.val + R)
  · intro k hk
    obtain ⟨hk,h0⟩ := mem_filter.mp hk
    have hn : k.val+1 ∈ s.need := by
      obtain ⟨pin,f,e,v,C,rfl,_,_⟩ := source_mem hs
      change f k = some 0 at h0
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨k,mem_univ _,by simp [h0,D2.armNeed]⟩))
    change k.val + R ∈ _
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,hn,mem_Ico.mpr ⟨by omega,by omega⟩⟩,
      by simpa only [Nat.add_sub_cancel] using (mem_filter.mp hk).2⟩
  · exact fun _ _ _ _ he => Fin.ext (Nat.add_right_cancel he)

theorem initial_norm (hd : 2 ≤ d) (hr : 1 ≤ R) (hs : s ∈ D2.sources d t)
    (a : D2.Span) (ha : a.1 ≠ 0) :
    let w := D2.freeWord R s a
    Bounded (D9.spinTable s (w.s,w.e) (keptSides w.st) (keptForward w.st)) (3 ^ w.deg) := by
  intro w σ hσ
  refine (spinTable_freeWord_le hd R s a ha σ hσ).trans ?_
  let S := univ.filter fun k : Fin t => k.val ∈ Icc a.1 a.2
  have h1 : ∏ k ∈ S, armBound s k ≤ (3:ℝ) ^ (D2.degreeAt R s a).1 := by
    refine (prod_le_prod₀ (fun k _ => armBound_nonneg hd s k) (fun k _ => arm_cap hd s k)).trans ?_
    rw [← prod_filter,prod_const]
    exact pow_le_pow_right₀ (by norm_num) (transitions_le hr hs a)
  have h2 : ∏ k ∈ S, sideRowBound (D2.row s k) ≤
      (3:ℝ) ^ (D2.degreeAt R s a).2.1 * 3 ^ (D2.degreeAt R s a).2.2 := by
    have hh := prod_le_prod₀ (s:=S) (fun k _ => sideRowBound_nonneg hd (D2.row s k))
      (fun k _ => side_cap hd (D2.row s k))
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum] at hh
    exact hh
  unfold spanInitBound
  rw [prod_mul_distrib]
  refine (mul_le_mul h1 h2 (prod_nonneg fun _ _ => sideRowBound_nonneg hd _) (by positivity)).trans ?_
  rw [← pow_add,← pow_add,← add_assoc]
  exact le_rfl

theorem center_count {r : Recipe d t} (hg : 1 ≤ g) (ht : g+1 < t)
    (hv : r.Valid) (h : Interior g R r) :
    r.src.centered.card ≤ grades (D2.beginReplay g R ∅ r.src).work := by
  classical
  let C := (cells g R r).flatMap (charges R r)
  have hsize : C.length = grades (D2.beginReplay g R ∅ r.src).work := by
    rw [cells_work hg ht hv h]
    simp [C,grades,words,List.filterMap_map,Function.comp_def,List.length_flatMap,charges_length]
  rw [← hsize]
  refine le_trans ?_ (show (C.map Prod.fst).toFinset.card ≤ C.length by
    simpa using List.toFinset_card_le (l:=C.map Prod.fst))
  refine card_le_card_of_injOn Fin.val ?_ (Fin.val_injective.injOn)
  intro k hk
  obtain ⟨j,hj⟩ := (mem_filter.mp (hv.center hk)).2
  have hu : k.val ∈ D2.support R r.src := by
    apply used_mem hv.mem
    right
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,by simp [Recipe.src,D2.selected,hj]⟩⟩
  obtain ⟨z,hz,hi⟩ := cells_cover hg ht hv h _ hu
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hj
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨_,List.mem_flatMap.mpr ⟨z,hz,axis_charge.mpr ⟨hi,hb,rfl⟩⟩,rfl⟩)

end CritFPTAS.CA1V2J.P12.altCodex
end
