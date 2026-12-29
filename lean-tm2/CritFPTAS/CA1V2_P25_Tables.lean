import CritFPTAS.CA1V2_P25_TabLayer
import CritFPTAS.CA1V2_P25_Budget
import CritFPTAS.CA1V2_P7_Init
import CritFPTAS.CA1V2_P7_Frontier

/-!
# CA-1 v2, P25. The real spin tables (`Budget.Tables`)

A recorded part is the restriction of a final replay to one block
(P5, `shape_of_frame`). P7 (`follows_induction`, `Follows.layers`) shows
that the words of its final local layer are the words of the full
final list visible in the block. Hence `TabLayer.table_bound` applies,
and `unit²` is below the allowance `W₀`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.Tab
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D3 D4 ConcreteCA1.L
open P12 P12.altCodex P3
open private P5.Shape P5.Shape.cost P5.Shape.degree P5.shape_of_frame P5.in_product
  from CritFPTAS.CA1V2_P5
open private Budget.base Budget.base_one Budget.eighteen Budget.fees from CritFPTAS.CA1V2_P25_Budget
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## Recorded parts are restrictions -/

theorem frame_hist {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {h : Replay d x.t}
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w h) : F.hist = h := by
  obtain ⟨_,_,hh⟩ := List.mem_flatMap.mp hF
  obtain ⟨_,_,hh⟩ := List.mem_flatMap.mp hh
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hh
  rfl

theorem extract {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {I : Part d x.t}
    (hc : c ∈ recorded L p x w) (hI : I ∈ c) :
    ∃ a ∈ finals L p x (permanents x.P w), ∃ bs ∈ D4.group L.block.g a a.work [], ∃ B ∈ bs,
      I.hist = D4.restrictTo L.block.g p.R a B ∧ I.cost = I.recd.base.cost L.block.toV1 ∧
      I.recd.base.udeg = (D4.restrictSource a.src B.span).degree p.R := by
  classical
  have hm := ((D9.mem_recorded L p x w c).mp hc).1
  obtain ⟨hc',_⟩ := List.mem_filter.mp hm
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc'
  refine ⟨a,ha,?_⟩
  unfold split at hc
  split at hc
  · simp at hc
  split at hc
  · simp at hc; simp [hc] at hI
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs,hfs,hv⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hv
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
    obtain ⟨F,hF,hG⟩ := P5.in_product hwire hG
    obtain ⟨a',ha',hF⟩ := P5.in_product hfs hF
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hG
    have hs := P5.shape_of_frame p x L v a B qs (D4.matrix wired) hF
    exact ⟨bs,hbs,B,hB,frame_hist hF,P5.Shape.cost hs,P5.Shape.degree hs⟩
  · contradiction

/-! ## Words of the final local layer -/

open P7.Shuffle P7.Shuffle.Sequence SC.Phi.N.lemmaB_inj_aux

theorem push_filterMap {α : Type} (x : Option α) (zs : List (Option α)) :
    (push x zs).filterMap id = (x :: zs).filterMap id := by
  rcases zs with _|⟨_|y,ys⟩ <;> cases x <;> rfl

theorem pack_filterMap {α : Type} (xs : List (Option α)) :
    (pack xs).filterMap id = xs.filterMap id := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pack_cons,push_filterMap]
    cases x with
    | none => simpa using ih
    | some a => simpa using ih

theorem words_face (ys : List (Item d)) : (ys.map face).filterMap id = words ys := by
  rw [List.filterMap_map]
  unfold words
  apply List.filterMap_congr rfl
  intro i _
  cases i <;> rfl

theorem visible_words (b : Block d) (xs : List (Item d)) :
    (xs.map (visible b)).filterMap id = (words xs).filter fun u => D4.inside b.span u.s := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | ob => simp_all [words,visible,face,jw]
    | wd u =>
      simp only [List.map_cons,words,List.filterMap_cons] at ih ⊢
      rw [List.filter_cons,← ih]
      by_cases hi : D4.inside b.span u.s = true <;> simp [visible,Item.lo,face,jw,hi]

theorem words_tracks {b : Block d} {xs ys : List (Item d)} (h : Tracks b xs ys) :
    words ys = (words xs).filter fun u => D4.inside b.span u.s := by
  rw [← words_face,← visible_words,← pack_filterMap,← pack_filterMap (xs.map _)]
  unfold Tracks at h
  rw [h]

theorem sub_flatMap {α β : Type} (f : α → List β) {xs : List α} {a : α} (ha : a ∈ xs) :
    (f a).Sublist (xs.flatMap f) := by
  induction xs with
  | nil => cases ha
  | cons y ys ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp ha with rfl|h
    · exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

/-! ## Fixed spans and blockers -/

theorem layer_fixed {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {n : ℕ}
    {a : Replay d x.t} (ha : a ∈ P3.layer L p x w n) :
    a.fixed = D2.fixedSpans L.block.g x.t (insert 0 (insert x.t (permanents x.P w)))
      (D2.support p.R a.src) := by
  induction n generalizing a with
  | zero => obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha; rfl
  | succ n ih =>
    rw [P3.layer_succ] at ha
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,j⟩,_,rfl⟩ := List.mem_map.mp h; have := ih hb; exact this
    · rw [List.mem_singleton.mp h]; have := ih hb; exact this

/-! ## Constants -/

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

include h in
theorem stage_le : stageBase d ≤ Budget.base hd ε h := by
  have hw : 1 ≤ wordBase hd ε := by
    refine le_trans ?_ (wordBase_large hd ε h)
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    have h2 : (1:ℝ) ≤ 2^90 := one_le_pow₀ (by norm_num)
    have hg : (0:ℝ) ≤ (D0.gap d (D0.small hd ε) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hs : 1 ≤ stageBase d := le_max_left _ _
  have hf : stageBase d ≤ D0.fibrePrice hd ε := by
    rw [show D0.fibrePrice hd ε = wordBase hd ε * stageBase d from rfl]
    nlinarith
  have he := D0.envelope_pos hd ε h
  unfold Budget.base Budget.fees
  have h1 : D0.fibrePrice hd ε ≤ |D0.fibrePrice hd ε| := le_abs_self _
  have h3 : 0 ≤ ((D0.trial hd ε : ℕ) : ℝ) * ((D0.copies d : ℝ) + 1) := by positivity
  have h4 := le_abs_self (D0.envelope hd ε h + |D0.fibrePrice hd ε| + |D0.staticPrice hd ε| +
      |(D0.layout hd ε).BZ12| + |(D0.layout hd ε).CZ12| + |(D0.tube hd ε h)⁻¹| +
      |D0.bumpCost| + Real.exp |SC.Z12.z12Ceps (D0.small hd ε) (D0.layout hd ε).CZ12|)
  have h5 := abs_nonneg (D0.staticPrice hd ε)
  have h6 := abs_nonneg (D0.layout hd ε).BZ12
  have h7 := abs_nonneg (D0.layout hd ε).CZ12
  have h8 := abs_nonneg (D0.tube hd ε h)⁻¹
  have h9 := abs_nonneg D0.bumpCost
  have h10 := (Real.exp_pos |SC.Z12.z12Ceps (D0.small hd ε) (D0.layout hd ε).CZ12|).le
  linarith

theorem contour_ge : 64 ≤ D0.contour hd ε := by
  unfold D0.contour
  dsimp only
  have hA : 3 ≤ 2 * ((D0.radius hd ε + 1) * ((d + 2) * (D0.roles d + 1) *
      (D0.layout hd ε).Dstar d + 1)) + 1 := by
    have : 1 ≤ (D0.radius hd ε + 1) * ((d + 2) * (D0.roles d + 1) *
      (D0.layout hd ε).Dstar d + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hB : 3 ≤ 2 * ((D0.lengthPrice hd ε + 1) * ((D0.layout hd ε).Caux + 1)) + 1 := by
    have : 1 ≤ (D0.lengthPrice hd ε + 1) * ((D0.layout hd ε).Caux + 1) :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hA) hB
  omega

include h in
theorem unit_sq : unit d ^ 2 ≤ Budget.allowance hd ε h := by
  have hA := Budget.eighteen hd ε h
  have hA1 : (1:ℝ) ≤ Budget.base hd ε h := by linarith
  have hs := stage_le hd ε h
  have hs1 : (1:ℝ) ≤ stageBase d := le_max_left _ _
  have hN : 16 ≤ D0.contour hd ε / 4 := by have := contour_ge hd ε; omega
  have hc : (36:ℝ) * 2048 ^ 4 ≤ Budget.base hd ε h ^ 12 :=
    (by norm_num : (36:ℝ) * 2048 ^ 4 ≤ 18 ^ 12).trans (pow_le_pow_left₀ (by norm_num) hA 12)
  have hu : unit d ^ 2 = 36 * 2048 ^ 4 * stageBase d ^ 4 := by
    unfold unit stagePrice; ring
  rw [hu,Budget.allowance]
  calc 36 * 2048 ^ 4 * stageBase d ^ 4 ≤ Budget.base hd ε h ^ 12 * Budget.base hd ε h ^ 4 :=
        mul_le_mul hc (pow_le_pow_left₀ (by linarith) hs 4) (by positivity) (by positivity)
    _ = Budget.base hd ε h ^ 16 := by rw [← pow_add]
    _ ≤ _ := pow_le_pow_right₀ hA1 hN

/-! ## The field -/

theorem tables_proof (hr : 1 ≤ p.R) : Budget.Tables hd Q ε h p x := by
  intro w hw c hc I hI ρ l hl σ hσ
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨a,ha,bs,hbs,B,hB,hh,hcost,hdeg⟩ := extract hc hI
  obtain ⟨l₁,_,he,_,hblk⟩ := P7.local_replay Q hd L₀ p x _ (D3.draw w ρ) a ha
  have hal := allocate hd hr hg Q ρ ha he hbs
  have hcv := hal.covers_work hd hr hg ha hbs
  have ha' : a ∈ P3.layer L₀ p x w (rounds L₀ p x (permanents x.P w)) := ha
  obtain ⟨ys,hy,ht⟩ := follows_induction hd hr hg hal.sorted hB
    (fun s hs hcs => init_tracks hd hr hg hal.sorted hB hs hcs) ha' hcv
  obtain ⟨_,k,_,_,hk,hkw,_⟩ := hy.layers Q (D3.draw w ρ)
  rw [hh] at hl ⊢
  have hlk := Option.some.inj (hl.symm.trans hk)
  let r := D4.restrictTo (L₀).block.g p.R a B
  have hs : r.src ∈ sources d x.t := restrict_mem hal.source_mem _
  have hP : ∀ i ∈ D4.blockers r, i ≤ x.t := by
    intro i hi
    rw [P23.blockers_restrict,hblk] at hi
    have hi' := (mem_filter.mp hi).1
    simp only [mem_insert] at hi'
    rcases hi' with rfl|rfl|hi'
    · exact Nat.zero_le _
    · exact le_rfl
    · exact perm_bound x w i hi'
  have hfix : r.fixed.Pairwise fun x y => x.2 < y.1 := by
    have hf := layer_fixed ha'
    have hu : ∀ i ∈ support p.R a.src ∪ insert 0 (insert x.t ∅), i ≤ x.t := by
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · exact support_bound hal.source_mem i hi
      · simp only [mem_insert] at hi
        rcases hi with rfl|rfl|hi
        · exact Nat.zero_le _
        · exact le_rfl
        · simp at hi
    have hsep := spans_separated hu (L₀).block.g
    have heq : support p.R a.src ∪ insert 0 (insert x.t ∅) =
        insert 0 (insert x.t (support p.R a.src)) := by
      ext i; simp only [mem_union,mem_insert,Finset.notMem_empty,or_false]; tauto
    rw [heq] at hsep
    have h1 : r.fixed.Sublist a.fixed := List.filter_sublist
    rw [hf] at h1
    exact (hsep.sublist (h1.trans List.filter_sublist)).imp fun h => by omega
  have hsub : (words r.work).Sublist (words l.work) := by
    rw [hlk,hkw,words_tracks ht]
    have hw1 : (words B.work).Sublist (words a.work) := by
      rw [← hal.full,← hal.free]
      exact (sub_flatMap Block.work hB).filterMap _
    have hin : ∀ u ∈ words B.work, D4.inside B.span u.s = true := by
      intro u hu
      obtain ⟨y,hy,hyu⟩ := List.mem_filterMap.mp hu
      cases y <;> simp at hyu
      subst hyu
      obtain ⟨h1,h2⟩ := hal.inside B hB _ hy
      have hlo := hal.inv.lohi _ (by
        rw [hal.full]
        obtain ⟨z,hz,hzu⟩ := List.mem_filterMap.mp (hw1.subset hu)
        cases z <;> simp at hzu
        exact hzu ▸ hz)
      simp only [Item.lo,Item.hi] at h1 h2 hlo
      exact decide_eq_true ⟨h1,hlo.trans h2⟩
    change (words B.work).Sublist _
    have := hw1.filter (fun u => D4.inside B.span u.s)
    rwa [List.filter_eq_self.mpr hin] at this
  have hb := table_bound hd Q (by omega) hr (D3.draw w ρ) r hs hP hfix hl hsub hσ
  have hD : total (r.src.degree p.R) ≤ I.cost := by
    rw [hcost,IRec.cost]
    change total (r.src.degree p.R) ≤ _
    rw [← show I.recd.base.udeg = r.src.degree p.R from hdeg]
    unfold total
    omega
  have hW := Budget.allowance_one hd ε h
  refine hb.trans ?_
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans unit_one) _) (unit_sq hd ε h) _).trans
    (pow_le_pow_right₀ hW hD)

end CritFPTAS.CA1V2J.P25.Tab
end
