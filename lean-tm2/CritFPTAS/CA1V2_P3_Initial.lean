import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.d6phiN_lemmaI

/-!
# CA-1 v2, P3. The starting value of a replay

CA1V2A-design.md:39–50 and words.md:61,136. Transport the conditional
letter law with the side names. The fixed spans use the two sentinels
before adding the permanent set. Isolate exactly the same free intervals
in both decompositions, so that each scalar is used once.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P3
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D3 AH.N.RD8S
variable {d m t g R : ℕ}

section Priorities

private theorem extend_perm (J K : Fin d) (β : Equiv.Perm (Fin (d - 1))) :
    ∃ τ : Equiv.Perm (Fin d), τ J = K ∧ ∀ j, τ (sideSlot J j) = sideSlot K (β j) := by
  cases d with
  | zero => exact Fin.elim0 J
  | succ n =>
    refine ⟨(finSuccEquiv' J).trans ((Equiv.optionCongr β).trans (finSuccEquiv' K).symm), ?_, ?_⟩
    · simp
    · intro j
      simp [sideSlot]

private theorem relabel_priority (Q : Quadrature d m) (v : Row d) (J K : Fin d)
    (β : Equiv.Perm (Fin (d - 1))) (τ : Equiv.Perm (Fin d))
    (ht : ∀ j, τ (sideSlot J j) = sideSlot K (β j))
    (π : Equiv.Perm (Fin d)) (i : Fin d) (l : Fin m) (hi : π i = J) (hk : τ J = K) :
    priority Q (relabel v β) ((τ * π, i), l) = priority Q v ((π, i), l) := by
  have hcard (b : Bool) : axisLabels (relabel v β) b = (axisLabels v b).map β.toEmbedding := by
    ext j
    simp only [axisLabels, mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    simp only [relabel, Function.comp_apply]
    constructor
    · exact fun h => ⟨β.symm j, h, β.apply_symm_apply j⟩
    · rintro ⟨k,h,rfl⟩
      rwa [Equiv.symm_apply_apply]
  have hτ (x : Fin d) : (τ * π).symm (τ x) = π.symm x := by
    apply (τ * π).injective
    rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  simp only [priority, slotL, Equiv.Perm.mul_apply, hi, hk, hcard, card_map, prod_map,
    Equiv.coe_toEmbedding, ← ht, markOf, hτ]

/-- The mean is independent of the chosen slot and equivariant in the other slots. -/
theorem mean_relabel (Q : Quadrature d m) (v : Row d) (J K : Fin d)
    (β : Equiv.Perm (Fin (d - 1))) :
    priorityMean Q (relabel v β) K = priorityMean Q v J := by
  obtain ⟨τ, hk, ht⟩ := extend_perm J K β
  let E : Equiv.Perm (Letter d × Fin m) :=
    ((Equiv.mulLeft τ).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)
  unfold priorityMean
  rw [← Equiv.sum_comp E]
  refine sum_congr rfl ?_
  rintro ⟨⟨π, i⟩, l⟩ _
  change piS Q (fun _ : Fin 1 => K) 0 ((τ * π, i), l) *
    priority Q (relabel v β) ((τ * π, i), l) = _
  by_cases hi : π i = J
  · rw [relabel_priority Q v J K β τ ht π i l hi hk]
    simp [piS, slotL, hi, hk, genLaw]
  · have hn : τ (π i) ≠ K := fun he => hi (τ.injective (he.trans hk.symm))
    simp [piS, slotL, hn, hi]

theorem mean_slot (Q : Quadrature d m) (v : Row d) (J K : Fin d) :
    priorityMean Q v K = priorityMean Q v J :=
  mean_relabel Q v J K (Equiv.refl _)

private def rowAt (Q : Quadrature d m) (s : Source d t) (e : Draw d m t)
    (a : ℕ → ℝ) (z : Fin t → Fin (d - 1) → ℝ) (k : Fin t)
    (β : Equiv.Perm (Fin (d - 1))) : ℝ :=
  rowWeight Q s e [] ⟨a, fun i j => if h : i < t then
    let k : Fin t := ⟨i, h⟩
    z k (if k ∈ s.centered then j else β j) else 0⟩ k

private lemma mean_rowAt (Q : Quadrature d m) (s : Source d t) (e : Draw d m t)
    (a : ℕ → ℝ) (z : Fin t → Fin (d - 1) → ℝ) (k : Fin t) :
    (∑ β, rowAt Q s e a z k β) =
      Fintype.card (Equiv.Perm (Fin (d - 1))) *
        rowVal Q (row s k) (decide (k ∈ s.centered)) (e k) (a k.val) (z k) := by
  by_cases h : k ∈ s.centered
  · simp [rowAt, rowWeight, h, rowVal, spinProduct, mul_comm]
  by_cases hv : (D2.labels (row s k)).Nonempty
  · have hn : (Fintype.card (Equiv.Perm (Fin (d - 1))) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [rowVal, decide_eq_true_eq, h, hv, if_false, if_true, meanRow, mul_div_cancel₀ _ hn]
    refine sum_congr rfl fun β _ => ?_
    rw [mean_relabel Q _ (slotL (e k).1), spinProduct, ← Equiv.prod_comp β]
    simp [rowAt, rowWeight, h, hv, relabel, mul_comm]
  · have hu (j : Fin (d - 1)) : selected (row s k j) ≠ true :=
      fun hj => hv ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    simp [rowAt, rowWeight, h, hv, sideVal, hu, rowVal]

private theorem mean_rows (Q : Quadrature d m) (s : Source d t) (e : Draw d m t)
    (a : ℕ → ℝ) (z : Fin t → Fin (d - 1) → ℝ) :
    (∑ β : Beta d t, ∏ k, rowAt Q s e a z k (β k)) =
      Fintype.card (Beta d t) *
        ∏ k, rowVal Q (row s k) (decide (k ∈ s.centered)) (e k) (a k.val) (z k) := by
  rw [← Fintype.prod_sum]
  simp only [mean_rowAt, prod_mul_distrib, prod_const, card_univ, Beta, Fintype.card_fun,
    Nat.cast_pow]

end Priorities


/-! ## Maximal spans (ConcreteCA1L_ORIG.lean:329–451) -/

section Spans

variable {U P : Finset ℕ} {z z' : D2.Span} {i : ℕ}

private lemma closed (hi : i ∈ U) (ht : i ≤ t) : i ∈ closeSet g t U :=
  mem_filter.mpr ⟨mem_range.mpr (by omega), i, hi, i, hi, le_rfl, le_rfl, by omega⟩

private lemma le_t (hi : i ∈ closeSet g t U) : i ≤ t :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)

structure Interval (g t : ℕ) (U : Finset ℕ) (z : D2.Span) : Prop where
  ord : z.1 ≤ z.2
  fill : Icc z.1 z.2 ⊆ closeSet g t U
  pred : z.1 = 0 ∨ z.1 - 1 ∉ closeSet g t U
  succ : z.2 + 1 ∉ closeSet g t U

theorem mem_spans : z ∈ spans g t U ↔ Interval g t U z := by
  simp only [spans, List.mem_map, mem_sort, runStarts, mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
    let C := closeSet g t U
    have e : a ≤ runEnd t C a ∧ Icc a (runEnd t C a) ⊆ C :=
      Nat.findGreatest_spec (P := fun b => a ≤ b ∧ Icc a b ⊆ C) (le_t ha)
        ⟨le_rfl, by simpa using ha⟩
    refine ⟨e.1, e.2, hp, ?_⟩
    change runEnd t C a + 1 ∉ C
    intro hn
    apply Nat.findGreatest_is_greatest (P := fun b => a ≤ b ∧ Icc a b ⊆ C)
      (Nat.lt_succ_self (runEnd t C a)) (le_t hn)
    refine ⟨le_trans e.1 (Nat.le_succ _), ?_⟩
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    rcases Nat.eq_or_lt_of_le h₂ with rfl | ht
    · exact hn
    · exact e.2 (mem_Icc.mpr ⟨h₁, Nat.le_of_lt_succ ht⟩)
  · intro h
    let C := closeSet g t U
    have ha := h.fill (mem_Icc.mpr ⟨le_rfl, h.ord⟩)
    have hb := h.fill (mem_Icc.mpr ⟨h.ord, le_rfl⟩)
    refine ⟨z.1, ⟨ha,h.pred⟩, Prod.ext rfl ?_⟩
    change runEnd t C z.1 = z.2
    have e : z.1 ≤ runEnd t C z.1 ∧ Icc z.1 (runEnd t C z.1) ⊆ C :=
      Nat.findGreatest_spec (P := fun b => z.1 ≤ b ∧ Icc z.1 b ⊆ C) (le_t hb) ⟨h.ord, h.fill⟩
    refine le_antisymm (le_of_not_gt fun hl => h.succ (e.2 (mem_Icc.mpr
      ⟨h.ord.trans (Nat.le_succ _), hl⟩))) ?_
    exact Nat.le_findGreatest (P := fun b => z.1 ≤ b ∧ Icc z.1 b ⊆ C)
      (le_t hb) ⟨h.ord, h.fill⟩

theorem nodup_spans (g t : ℕ) (U : Finset ℕ) : (spans g t U).Nodup :=
  List.Nodup.map (fun _ _ h => congrArg Prod.fst h) (sort_nodup _ _)

theorem Interval.le (h : Interval g t U z) : z.2 ≤ t :=
  le_t (h.fill (mem_Icc.mpr ⟨h.ord, le_rfl⟩))

theorem Interval.contains (h : Interval g t U z) {a b : ℕ}
    (hi : i ∈ Icc z.1 z.2) (hi' : i ∈ Icc a b)
    (hf : Icc a b ⊆ closeSet g t U) : z.1 ≤ a ∧ b ≤ z.2 := by
  rw [mem_Icc] at hi hi'
  constructor
  · by_contra hc
    exact (h.pred.resolve_left (by omega)) (hf (mem_Icc.mpr ⟨by omega,by omega⟩))
  · by_contra hc
    exact h.succ (hf (mem_Icc.mpr ⟨by omega,by omega⟩))

theorem Interval.unique (h : Interval g t U z) (h' : Interval g t U z')
    (hi : i ∈ Icc z.1 z.2) (hi' : i ∈ Icc z'.1 z'.2) : z = z' := by
  have e := h.contains hi hi' h'.fill
  have f := h'.contains hi' hi h.fill
  exact Prod.ext (le_antisymm e.1 f.1) (le_antisymm f.2 e.2)

theorem exists_interval (hi : i ∈ closeSet g t U) :
    ∃ z ∈ spans g t U, i ∈ Icc z.1 z.2 := by
  let C := closeSet g t U
  have start : ∀ i ∈ C, ∃ a ∈ runStarts C, a ≤ i ∧ Icc a i ⊆ C := by
    intro j hj
    induction j with
    | zero => exact ⟨0, mem_filter.mpr ⟨hj, Or.inl rfl⟩, le_rfl, by simpa using hj⟩
    | succ n ih =>
      by_cases hn : n ∈ C
      · obtain ⟨a, ha, hle, hf⟩ := ih hn
        refine ⟨a, ha, by omega, fun j hj' => ?_⟩
        rw [mem_Icc] at hj'
        rcases Nat.eq_or_lt_of_le hj'.2 with rfl | ht
        · exact hj
        · exact hf (mem_Icc.mpr ⟨hj'.1, Nat.le_of_lt_succ ht⟩)
      · exact ⟨n + 1, mem_filter.mpr ⟨hj, Or.inr (by simpa)⟩, le_rfl, by simpa using hj⟩
  obtain ⟨a, ha, hle, hf⟩ := start i hi
  exact ⟨(a, runEnd t C a), List.mem_map.mpr ⟨a, (mem_sort _).mpr ha, rfl⟩,
    mem_Icc.mpr ⟨hle, Nat.le_findGreatest (P := fun b => a ≤ b ∧ Icc a b ⊆ C)
      (le_t hi) ⟨hle,hf⟩⟩⟩

private theorem Interval.witness (h : Interval g t U z) (hu : ∀ x ∈ U, x ≤ t)
    (hi : i ∈ Icc z.1 z.2) :
    ∃ a ∈ U, ∃ b ∈ U, a ≤ i ∧ i ≤ b ∧ b ≤ a + g ∧ z.1 ≤ a ∧ b ≤ z.2 := by
  obtain ⟨a,ha,b,hb,h₁,h₂,h₃⟩ := (mem_filter.mp (h.fill hi)).2
  refine ⟨a,ha,b,hb,h₁,h₂,h₃,h.contains hi (mem_Icc.mpr ⟨h₁,h₂⟩) ?_⟩
  intro j hj
  rw [mem_Icc] at hj
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hj.2.trans (hu b hb))),
    a,ha,b,hb,hj.1,hj.2,h₃⟩

theorem Interval.ends (h : Interval g t U z) (hu : ∀ x ∈ U, x ≤ t) :
    z.1 ∈ U ∧ z.2 ∈ U := by
  obtain ⟨a,ha,_,_,ha',_,_,ha'',_⟩ := h.witness hu (mem_Icc.mpr ⟨le_rfl,h.ord⟩)
  obtain ⟨_,_,b,hb,_,hb',_,_,hb''⟩ := h.witness hu (mem_Icc.mpr ⟨h.ord,le_rfl⟩)
  exact ⟨le_antisymm ha' ha'' ▸ ha, le_antisymm hb'' hb' ▸ hb⟩


theorem Interval.gap (h : Interval g t U z) (hu : ∀ x ∈ U, x ≤ t)
    (hi : i ∈ U) (hn : InEnl g z i) : i ∈ Icc z.1 z.2 := by
  obtain ⟨ha,hb⟩ := h.ends hu
  obtain ⟨hl,hr⟩ := hn
  apply mem_Icc.mpr
  constructor
  · by_contra hc
    apply h.pred.resolve_left (by omega)
    have := h.ord
    have := h.le
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), i, hi, z.1, ha, by omega, by omega, hl⟩
  · by_contra hc
    apply h.succ
    have := hu i hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), z.2, hb, i, hi, by omega, by omega, hr⟩

private lemma mono_close {V : Finset ℕ} (hu : U ⊆ V) : closeSet g t U ⊆ closeSet g t V := by
  intro i hi
  obtain ⟨hi,a,ha,b,hb,h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,a,hu ha,b,hu hb,h⟩

private lemma not_touched :
    ¬ (witOf g P z).isSome ↔ ∀ i ∈ P, ¬ InEnl g z i := by
  unfold witOf
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    simp only [Option.isSome_some, not_true_eq_false, false_iff]
    exact fun hn => hn i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  · rename_i h
    exact iff_of_true (by simp) (fun i hi hi' => h ⟨i,mem_filter.mpr ⟨hi,hi'⟩⟩)

/-- A free work item is precisely an original span with no permanent witness. -/
theorem free_iff (hg : 1 ≤ g) (hu : ∀ x ∈ U, x ≤ t) (hp : ∀ x ∈ P, x ≤ t) :
    z ∈ spans g t (U ∪ P) ∧ Disjoint P (Icc z.1 z.2) ↔
      z ∈ spans g t U ∧ ¬ (witOf g P z).isSome := by
  have hup : ∀ x ∈ U ∪ P, x ≤ t :=
    fun x hx => (mem_union.mp hx).elim (hu x) (hp x)
  rw [mem_spans, mem_spans, not_touched]
  constructor
  · rintro ⟨h,hd⟩
    have notnear (i) (hi : i ∈ P) (hn : InEnl g z i) : False :=
      disjoint_left.mp hd hi (h.gap hup (mem_union_right _ hi) hn)
    refine ⟨⟨h.ord, ?_, h.pred.imp_right (fun hn hx => hn (mono_close subset_union_left hx)),
      fun hx => h.succ (mono_close subset_union_left hx)⟩,notnear⟩
    intro i hi
    obtain ⟨a,ha,b,hb,h₁,h₂,h₃,h₄,h₅⟩ := h.witness hup hi
    exact mem_filter.mpr ⟨(mem_filter.mp (h.fill hi)).1,
      a,(mem_union.mp ha).resolve_right fun he => notnear a he ⟨by omega, by omega⟩,
      b,(mem_union.mp hb).resolve_right fun he => notnear b he ⟨by omega, by omega⟩,h₁,h₂,h₃⟩
  · rintro ⟨h,hn⟩
    have ho := h.ord
    have front (i : ℕ) (hi : i + 1 = z.1 ∨ i = z.2 + 1)
        (hc : i ∈ closeSet g t (U ∪ P)) : i ∈ closeSet g t U := by
      obtain ⟨ht,a,ha,b,hb,h₁,h₂,h₃⟩ := mem_filter.mp hc
      have h₄ : i ≤ t := le_t hc
      rcases eq_or_ne a i with rfl | hne
      · exact closed ((mem_union.mp ha).resolve_right fun he => hn _ he ⟨by omega, by omega⟩) h₄
      rcases eq_or_ne b i with rfl | hne'
      · exact closed ((mem_union.mp hb).resolve_right fun he => hn _ he ⟨by omega, by omega⟩) h₄
      exact mem_filter.mpr ⟨ht,
        a,(mem_union.mp ha).resolve_right fun he => hn a he ⟨by omega,by omega⟩,
        b,(mem_union.mp hb).resolve_right fun he => hn b he ⟨by omega,by omega⟩,h₁,h₂,h₃⟩
    refine ⟨⟨ho, h.fill.trans (mono_close subset_union_left), ?_,
      fun hc => h.succ (front _ (Or.inr rfl) hc)⟩, ?_⟩
    · by_cases hz : z.1 = 0
      · exact Or.inl hz
      · exact Or.inr fun hc => h.pred.resolve_left hz (front _ (Or.inl (by omega)) hc)
    · refine disjoint_left.mpr fun i hi hi' => hn _ hi ?_
      rw [mem_Icc] at hi'
      exact ⟨by omega,by omega⟩

private def freeSpans (g t : ℕ) (P U : Finset ℕ) :=
  (spans g t (U ∪ P)).filter fun z => decide (Disjoint P (Icc z.1 z.2))

private lemma partition_spans (hg : 1 ≤ g) (hu : ∀ x ∈ U, x ≤ t) (hp : ∀ x ∈ P, x ≤ t)
    (h0 : 0 ∈ P) (ht : t ∈ P) (f : D2.Span → ℝ) :
    ((freeSpans g t P U).map f).prod * ((fixedSpans g t P U).map f).prod =
      ((spans g t (insert 0 (insert t U))).map f).prod := by
  let B := insert 0 (insert t U)
  have hb : ∀ i ∈ B, i ≤ t := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · omega
    rcases mem_insert.mp hi with rfl | hi
    · exact le_rfl
    exact hu i hi
  have e : U ∪ P = B ∪ P := by
    ext i
    simp only [B, mem_union, mem_insert]
    grind
  have perm : List.Perm (freeSpans g t P U)
      ((spans g t B).filter fun z => !(witOf g P z).isSome) := by
    apply (List.perm_ext_iff_of_nodup ((nodup_spans _ _ _).filter _)
      ((nodup_spans _ _ _).filter _)).mpr
    intro z
    simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
      e, free_iff hg hb hp, Bool.not_eq_true]
  rw [(perm.map f).prod_eq, mul_comm]
  simpa only [fixedSpans,B,decide_not, Bool.decide_eq_true] using List.prod_map_filter_mul_prod_map_filter_not
    (fun z => (witOf g P z).isSome = true) f (spans g t B)

private lemma prod_over_spans (f : D2.Span → ℝ) (hi : i ∈ closeSet g t U)
    (v : ℝ) (hf : ∀ z ∈ spans g t U, f z = if i ∈ Icc z.1 z.2 then v else 1) :
    ((spans g t U).map f).prod = v := by
  obtain ⟨z,hz,hi⟩ := exists_interval hi
  rw [← List.prod_toFinset f (nodup_spans _ _ _), prod_eq_single_of_mem z
    (List.mem_toFinset.mpr hz), hf z hz, if_pos hi]
  intro z' hz' hn
  rw [List.mem_toFinset] at hz'
  rw [hf z' hz', if_neg]
  exact fun he => hn ((mem_spans.mp hz').unique (mem_spans.mp hz) he hi)

end Spans


/-! ## Locating an actual last incidence (pivots.md:127–137) -/

section Support
variable {s : Source d t}

theorem source_mem (hs : s ∈ sources d t) :
    ∃ pin f e v C, s = source pin f e v C ∧ f ∈ transitions t ∧ C ⊆ priorityTimes v := by
  obtain ⟨pin,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨f,hf,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨e,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨v,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hs
  refine ⟨pin,f,e,v,C,rfl,?_,?_⟩
  · simpa only [tables, ordered, mem_sort] using hf
  · simpa only [centers, ordered, mem_sort, mem_powerset] using hC

def Used (s : Source d t) (k : Fin t) :=
  s.transition k ≠ none ∨ (D2.labels (row s k)).Nonempty

theorem centered_used (hs : s ∈ sources d t) (k : Fin t) (h : k ∈ s.centered) : Used s k := by
  obtain ⟨pin,f,e,v,C,rfl,_,hc⟩ := source_mem hs
  obtain ⟨j,hj⟩ := (mem_filter.mp (hc h)).2
  right
  rw [row_source]
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,by simp [selected,hj]⟩⟩

private theorem arm_mem {k : Fin t} {i : ℕ} (h : i ∈ armSites k.val (s.transition k)) :
    i ∈ support R s :=
  mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,h⟩))

private theorem side_mem {k : Fin t} (h : (D2.labels (row s k)).Nonempty) :
    k.val ∈ support R s :=
  mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,by simp [h]⟩)

theorem long_valid (hs : s ∈ sources d t) (k : Fin t) {r : ℕ}
    (h : s.transition k = some (r + 2)) : r < k.val := by
  obtain ⟨pin,f,e,v,C,rfl,hf,_⟩ := source_mem hs
  change f k = _ at h
  have ho := Fintype.mem_piFinset.mp (mem_filter.mp hf).1 k
  unfold selOpts at ho
  split at ho <;> simp [h] at ho
  omega

theorem used_mem (hs : s ∈ sources d t) (k : Fin t) (h : Used s k) : k.val ∈ support R s := by
  rcases h with h | h
  · apply arm_mem (k := k)
    rcases he : s.transition k with _ | (_ | _ | r)
    · contradiction
    · simp [armSites]
    · simp [armSites]
    · simp [armSites, (long_valid hs k he).le]
  · exact side_mem h

private theorem need_origin (hs : s ∈ sources d t) {i : ℕ} (hi : i ∈ s.need) :
    i ≤ t ∧ (i = 0 ∨ i ∈ support R s ∨ ∃ k : Fin t, i = k.val + 1 ∧ Used s k) := by
  have ha (k : Fin t) (l : Ends) (h : i ∈ armNeed k.val l (s.transition k)) :
      i ≤ t ∧ (i = 0 ∨ i ∈ support R s ∨ ∃ k : Fin t, i = k.val + 1 ∧ Used s k) := by
    have huv : Used s k := Or.inl (by intro hn; simp [hn,armNeed] at h)
    have h1 : i = k.val ∨ i = k.val + 1 ∨ i ∈ armSites k.val (s.transition k) := by
      rcases he : s.transition k with _ | (_ | _ | r)
      · simp [he,armNeed] at h
      · simp [he,armNeed] at h
        exact Or.inr (Or.inl h)
      · simp only [he,armNeed,D2.optional] at h
        split at h <;> simp at h <;> tauto
      · have := long_valid hs k he
        simp only [he,armNeed,D2.optional] at h
        simp only [armSites,mem_Icc]
        split_ifs at h <;> simp at h <;> omega
    rcases h1 with rfl | he | he
    · exact ⟨by omega,Or.inr (Or.inl (used_mem hs k huv))⟩
    · exact ⟨by omega,Or.inr (Or.inr ⟨k,he,huv⟩)⟩
    · refine ⟨?_,Or.inr (Or.inl (arm_mem he))⟩
      rcases h' : s.transition k with _ | (_ | _ | r) <;> simp [h',armSites] at he <;> omega
  obtain ⟨pin,f,e,v,C,rfl,_,_⟩ := source_mem hs
  change i ∈ requested pin f e v at hi
  simp only [requested,mem_union,mem_biUnion,mem_univ,true_and] at hi
  rcases hi with (hi | ⟨k,hk⟩) | ⟨k,hk⟩
  · unfold D2.optional at hi
    split at hi <;> simp at hi
    exact ⟨by omega, Or.inl hi⟩
  · exact ha k (e k) hk
  · unfold sideNeed at hk
    split at hk
    · rename_i hv
      obtain ⟨j,hj⟩ := hv
      rw [mem_singleton] at hk
      subst i
      refine ⟨by omega,Or.inr (Or.inl (side_mem (k := k) ?_))⟩
      rw [row_source]
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,by simp [selected,hj]⟩⟩
    · simp at hk

theorem support_next (hs : s ∈ sources d t) {i : ℕ} (hi : i ∈ support R s) :
    i ≤ t ∧ (i = 0 ∨ i + 1 ∈ support R s ∨ ∃ k : Fin t, i = k.val ∧ Used s k) := by
  simp only [support,mem_union,mem_image,mem_biUnion,mem_univ,true_and,raw] at hi
  rcases hi with ((hi | ⟨q,⟨j,hj,hq⟩,rfl⟩) | ⟨k,hk⟩) | ⟨k,hk⟩
  · unfold D2.optional at hi
    split at hi <;> simp at hi
    exact ⟨by omega, Or.inl hi⟩
  · obtain ⟨hle,hj'⟩ := need_origin (R := R) hs hj
    rw [mem_Ico] at hq
    refine ⟨by omega,?_⟩
    by_cases h0 : q - R = 0
    · exact Or.inl h0
    right
    by_cases hn : q + 1 < j + R
    · left
      exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨q+1,mem_biUnion.mpr ⟨j,hj,mem_Ico.mpr ⟨by omega,hn⟩⟩,by omega⟩)))
    rcases hj' with h | h | ⟨k,h,hk⟩
    · omega
    · left
      rwa [show q - R + 1 = j by omega]
    · exact Or.inr ⟨k,by omega,hk⟩
  · have hu : Used s k := Or.inl (by intro hn; simp [armSites,hn] at hk)
    by_cases he : i = k.val
    · exact ⟨by omega,Or.inr (Or.inr ⟨k,he,hu⟩)⟩
    suffices i ≤ k.val ∧ i + 1 ∈ armSites k.val (s.transition k) from
      ⟨by omega,Or.inr (Or.inl (arm_mem this.2))⟩
    rcases h : s.transition k with _ | (_ | _ | r) <;>
      simp [armSites,h] at hk ⊢ <;> omega
  · split at hk
    · rename_i hv
      rw [mem_singleton] at hk
      exact ⟨by omega, Or.inr (Or.inr ⟨k,hk,Or.inr hv⟩)⟩
    · simp at hk

theorem support_bound (hs : s ∈ sources d t) : ∀ i ∈ support R s, i ≤ t :=
  fun _ hi => (support_next hs hi).1

end Support


/-! ## Reconstruction of a span before projection -/

section Reconstruct
variable {s : Source d t} {P : Finset ℕ} {z : D2.Span}
  (Q : Quadrature d m) (e : Draw d m t) (σ : Spins d)

private def owners (t : ℕ) (z : D2.Span) := univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2

private lemma side_factor {k : Fin t} {j : Fin (d-1)}
    (hj : selected (row s k j) = true) :
    rowWeight Q s e [⟨k.val,j⟩] σ k * σ.side ⟨k.val,j⟩ = rowWeight Q s e [] σ k := by
  simp only [rowWeight,List.mem_singleton,Side.mk.injEq,true_and,List.not_mem_nil,if_false]
  rw [mul_assoc, ← prod_mul_prod_compl {j}, ← prod_mul_prod_compl {j}
    (fun l => sideVal d (σ.a k.val) (σ.z k.val l) (row s k l))]
  have hn (l : Fin (d-1)) (hl : l ∈ ({j} : Finset _)ᶜ) : l ≠ j := by simpa using hl
  simp only [prod_singleton, if_true]
  rw [prod_congr rfl (fun l hl => if_neg (hn l hl))]
  unfold Spins.side
  simp only [sideVal, hj, if_true, sideScalar]
  ring

private lemma side_span {k : Fin t} (hk : k ∈ owners t z) {j : Fin (d-1)}
    (hj : selected (row s k j) = true) :
    initialTable Q s e z [⟨k.val,j⟩] [] σ * σ.side ⟨k.val,j⟩ =
      initialTable Q s e z [] [] σ := by
  let y : Side d := ⟨k.val,j⟩
  have ho : ∀ l ∈ (owners t z).erase k, rowWeight Q s e [y] σ l = rowWeight Q s e [] σ l := by
    intro l hl
    have hn : l.val ≠ k.val := fun hh => (mem_erase.mp hl).1 (Fin.ext hh)
    simp [rowWeight,y,hn]
  change _ * (∏ l ∈ owners t z, rowWeight Q s e [y] σ l) * σ.side y =
    _ * ∏ l ∈ owners t z, rowWeight Q s e [] σ l
  rw [mul_assoc, ← prod_erase_mul _ _ hk, ← prod_erase_mul _
    (rowWeight Q s e [] σ) hk, prod_congr rfl ho, mul_assoc _ _ (σ.side y)]
  rw [show rowWeight Q s e [y] σ k * σ.side y = _ from side_factor Q e σ hj]

private lemma arm_factor {k : Fin t} (hk : s.transition k ≠ none) :
    armWeight s [(k.val,FM.F)] σ k * σ.forward (k.val,FM.F) = armWeight s [] σ k := by
  cases h : s.transition k with
  | none => contradiction
  | some j =>
    simp only [armWeight,List.mem_singleton,if_true,h,List.not_mem_nil,if_false,
      transitionVal,Spins.forward]
    split <;> ring

private lemma arm_span {k : Fin t} (hk : k ∈ owners t z) (hs : s.transition k ≠ none) :
    initialTable Q s e z [] [(k.val,FM.F)] σ * σ.forward (k.val,FM.F) =
      initialTable Q s e z [] [] σ := by
  have ho : ∀ l ∈ (owners t z).erase k,
      armWeight s [(k.val,FM.F)] σ l = armWeight s [] σ l := by
    intro l hl
    have hn : l.val ≠ k.val := fun hh => (mem_erase.mp hl).1 (Fin.ext hh)
    simp [armWeight,hn]
  change _ * (∏ l ∈ owners t z, armWeight s [(k.val,FM.F)] σ l) * _ *
    σ.forward (k.val,FM.F) = _ * (∏ l ∈ owners t z, armWeight s [] σ l) * _
  rw [mul_right_comm, mul_assoc _ (∏ l ∈ owners t z, armWeight s [(k.val,FM.F)] σ l),
    ← prod_erase_mul _ _ hk, ← prod_erase_mul _ (armWeight s [] σ) hk,
    prod_congr rfl ho, mul_assoc _ _ (σ.forward _), arm_factor σ hs]

private theorem free_eval (hs : s ∈ sources d t)
    (hp : ∀ i ∈ P, i ≤ t) (h0 : 0 ∈ P) (ht : t ∈ P)
    (hz : z ∈ freeSpans g t P (support R s)) :
    let w := freeWord R s z
    (expose w.st (initialTable Q s e (w.s,w.e) (keptSides w.st) (keptForward w.st))).eval σ =
      initialTable Q s e z [] [] σ := by
  obtain ⟨hz,hd⟩ := List.mem_filter.mp hz
  have hd' := disjoint_left.mp (of_decide_eq_true hd)
  have hi := mem_spans.mp hz
  have he : z.2 ∈ Icc z.1 z.2 := mem_Icc.mpr ⟨hi.ord,le_rfl⟩
  have hne := fun h : z.2 ∈ P => hd' h he
  have hu : z.2 ∈ support R s :=
    (mem_union.mp (hi.ends fun j hj => (mem_union.mp hj).elim
      (support_bound hs j) (hp j)).2).resolve_right hne
  have hlt : z.2 < t := lt_of_le_of_ne hi.le (by rintro h; exact hne (h.symm ▸ ht))
  let k : Fin t := ⟨z.2,hlt⟩
  have hk : k ∈ owners t z := mem_filter.mpr ⟨mem_univ _,he⟩
  have hv : Used s k := by
    rcases (support_next hs hu).2 with h | h | ⟨l,h,hl⟩
    · exact (hne (h.symm ▸ h0)).elim
    · exact (hi.succ (closed (mem_union_left _ h) hlt)).elim
    · exact (show l = k from Fin.ext h.symm) ▸ hl
  change (expose (lastState s z.2) (initialTable Q s e z (keptSides (lastState s z.2))
    (keptForward (lastState s z.2)))).eval σ = _
  rw [lastState, dif_pos hlt]
  dsimp only
  split
  · rename_i hn
    simpa only [Factor.eval, expose, keptSides, keptForward, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] using
      side_span Q e σ hk (mem_filter.mp (Finset.min'_mem _ hn)).2
  · rename_i hn
    simpa only [Factor.eval, expose, keptSides, keptForward, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] using arm_span Q e σ hk (hv.resolve_right hn)

private theorem work_words (U P : Finset ℕ) (s : Source d t) :
    words ((spans g t (U ∪ P)).map (item R s P)) =
      (freeSpans g t P U).map (freeWord R s) := by
  unfold freeSpans
  generalize spans g t (U ∪ P) = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : Disjoint P (Icc a.1 a.2) <;>
      simp [words, item, h] at ih ⊢ <;> exact ih

private theorem prod_covered (f : Fin t → ℝ) {U : Finset ℕ}
    (hf : ∀ k : Fin t, k.val ∉ U → f k = 1) :
    ((spans g t U).map fun z => ∏ k ∈ owners t z, f k).prod = ∏ k, f k := by
  simp only [owners,prod_filter]
  rw [← List.prod_toFinset _ (nodup_spans _ _ _), prod_comm]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : k.val ∈ U
  · rw [List.prod_toFinset _ (nodup_spans _ _ _)]
    exact prod_over_spans _ (closed hk k.isLt.le) _ (fun _ _ => rfl)
  · simp [hf k hk]

theorem initial_eval (hg : 1 ≤ g) (hs : s ∈ sources d t) {Pi : Finset ℕ}
    (hp : ∀ i ∈ Pi, i ≤ t) :
    (D3.initial Q e (beginReplay g R Pi s)).eval σ =
      initialVal d (σ.a 0) s.initial * (∏ k, transitionVal d σ.a k (s.transition k)) *
        ∏ k, rowWeight Q s e [] σ k := by
  let P := insert 0 (insert t Pi)
  let U := support R s
  let B := insert 0 (insert t U)
  have h0 : 0 ∈ P := mem_insert_self _ _
  have ht : t ∈ P := mem_insert_of_mem (mem_insert_self _ _)
  have hP : ∀ i ∈ P, i ≤ t := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · omega
    rcases mem_insert.mp hi with rfl | hi
    · exact le_rfl
    exact hp i hi
  let f := fun z => initialTable Q s e z [] [] σ
  have hav (k : Fin t) (hk : k.val ∉ B) : ¬ Used s k :=
    fun h => hk (mem_insert_of_mem (mem_insert_of_mem (used_mem hs k h)))
  have ha : ∀ k : Fin t, k.val ∉ B → armWeight s [] σ k = 1 := by
    intro k hk
    have hn : s.transition k = none := by_contra fun h => hav k hk (Or.inl h)
    simp [armWeight,hn,transitionVal]
  have hr : ∀ k : Fin t, k.val ∉ B → rowWeight Q s e [] σ k = 1 := by
    intro k hk
    have hn : k ∉ s.centered := fun h => hav k hk (centered_used hs k h)
    have hv : ¬ (D2.labels (row s k)).Nonempty := fun h => hav k hk (Or.inr h)
    have hj (j : Fin (d-1)) : selected (row s k j) ≠ true :=
      fun h => hv ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    simp [rowWeight,hn,hv,sideVal,hj]
  have hi : ((spans g t B).map fun z =>
      if z.1 = 0 then initialVal d (σ.a 0) s.initial else 1).prod =
      initialVal d (σ.a 0) s.initial := by
    apply prod_over_spans _ (closed (show 0 ∈ B from mem_insert_self _ _) (Nat.zero_le t))
    intro z _
    simp
  calc
    _ = ((freeSpans g t P U).map f).prod * ((fixedSpans g t P U).map f).prod := by
      simp only [Layer.eval, D3.initial, beginReplay, work_words, List.map_map,
        Function.comp_def]
      congr 1
      exact congrArg List.prod (List.map_congr_left fun z hz => free_eval Q e σ hs hP h0 ht hz)
    _ = ((spans g t B).map f).prod := partition_spans hg (support_bound hs) hP h0 ht f
    _ = _ := by
      simp only [f, initialTable, List.prod_map_mul]
      erw [hi, prod_covered _ ha, prod_covered _ hr]
      simp [armWeight]

end Reconstruct


theorem perm_bound (x : Instc d) (w : Word d x.t) :
    ∀ i ∈ permanents x.P w, i ≤ x.t :=
  fun _ hi => Nat.le_of_lt_succ (mem_range.mp (permBare_subset_range x.P w hi))

/-- Before any reduction, the Gibbs integrand is already the physical replay weight. -/
theorem start_eq (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (hg : 1 ≤ L.block.g) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (s : Source d x.t) (hs : s ∈ original x) (I : Finset x.V) :
    value Q L p x w ρ (start L p x (permanents x.P w) s) I = bracket Q x w ρ s I := by
  let e := draw w ρ
  let a := fun i => if h : i < x.t then spinV I (pivAt x.P w ⟨i,h⟩) else 0
  let z (k : Fin x.t) (j : Fin (d - 1)) :=
    spinO I (slotAt x.P w k (sideSlot (slotL (e k).1) j))
  let b := start L p x (permanents x.P w) s
  let v := D3.average x w s (D3.initial Q e b) I
  have hc : (Fintype.card (Beta d x.t) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hv : v = initialVal d (a 0) s.initial *
        (∏ k, transitionVal d a k (s.transition k)) *
        ∏ k, rowVal Q (row s k) (decide (k ∈ s.centered)) (e k) (a k.val) (z k) := by
    have he (β : Beta d x.t) :
        (D3.initial Q e b).eval (physical x w s β I) =
          initialVal d (a 0) s.initial * (∏ k, transitionVal d a k (s.transition k)) *
            ∏ k, rowAt Q s e a z k (β k) := by
      unfold b start
      rw [initial_eval Q e _ hg hs (perm_bound x w)]
      congr 1
    unfold v D3.average
    simp_rw [he]
    rw [← mul_sum, mean_rows, mul_left_comm, mul_div_cancel_left₀ _ hc]
  change ((if s.sign then -v else v : ℝ) : ℂ) = (scalar Q s e a z : ℂ)
  rw [hv]
  cases h : s.sign <;> simp [scalar,h]

/-- The signed coefficient of one replay, including its original three powers. -/
def weight (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : U3) (a : Replay d x.t) : ℂ :=
  mon (a.src.degree p.R) u *
    ∑ I ∈ indepSets x.P.G x.P.S, (gibbsW x.P I : ℂ) * value Q L p x w ρ a I

private lemma exchange {α β : Type} (S : Finset α) (l : List β) (f : α → β → ℂ) :
    (∑ i ∈ S, (l.map (f i)).sum) = (l.map fun b => ∑ i ∈ S, f i b).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

theorem gap_pos (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    1 ≤ (plan hd Q ε h).block.g :=
  le_trans (by decide : 1 ≤ 6) (le_max_left _ _)

/-- P2 followed by the initial replay and Gibbs reindexing (KIDN_pivots_w2_layer.lean:84). -/
theorem grouped_start (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (ho : OK (plan hd Q ε h).K ε p x)
    (w : Word d x.t) (hw : x.P.live w) (ρ : Fin x.t → Fin m) (u : U3) :
    evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Q p.R x.t w ρ) =
      (((original x).map (start (plan hd Q ε h) p x (permanents x.P w))).map
        (weight Q (plan hd Q ε h) p x w ρ u)).sum := by
  have ht : 1 ≤ x.t := ho.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hb := (SC.KID.bare_path_simple x.P w).1 hw
  have e : evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Q p.R x.t w ρ) =
      ∑ I ∈ indepSets x.P.G x.P.S, (gibbsW x.P I : ℂ) * SC.KID.cPolAt x.P Q p.R w ρ u I := by
    simp [evalC3,Cpoly,Nat.ne_of_gt ht,hb,SC.KID.cPolAt,map_sum,map_mul,mul_sum]
  rw [e, List.map_map]
  let f := fun (I : Finset x.V) (s : Source d x.t) =>
    (gibbsW x.P I : ℂ) * (mon (s.degree p.R) u * bracket Q x w ρ s I)
  refine Eq.trans ?_ ((exchange (indepSets x.P.G x.P.S) (original x) f).trans ?_)
  · refine sum_congr rfl fun I hI => ?_
    rw [initial_proof hd Q ε h p x ho w hw ρ u I hI, ← List.sum_map_mul_left]
  · refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
    simp only [Function.comp_apply, weight, start_eq Q _ p x (gap_pos hd Q ε h) w ρ s hs,
      f, mul_sum]
    exact sum_congr rfl fun I _ => mul_left_comm _ _ _



/-! ## Initialization for the root reduction

For reachability only, the dummy span bound t+1 suffices. The degree
lower bound here uses a real selected coordinate. A transition charges
the bit at its departure or the previous pivot, and an uncharged side
must select one of the two other coordinates.
-/

section Init

variable {s : Source d t} {P : Finset ℕ} {z : D2.Span}

private theorem used_charge (hs : s ∈ sources d t) {k : Fin t} (hk : Used s k) :
    k.val ∈ s.need ∨ k.val+1 ∈ s.need ∨ ∃ b, (axisLabels (row s k) b).Nonempty := by
  obtain ⟨pin,f,e,v,C,rfl,_,_⟩ := source_mem hs
  rcases hk with h | h
  · change f k ≠ none at h
    have hn (i : ℕ) (hi : i ∈ armNeed k.val (e k) (f k)) :
        i ∈ (source pin f e v C).need :=
      mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,hi⟩))
    rcases he : f k with _ | (_ | _ | r)
    · contradiction
    · exact Or.inr (Or.inl (hn _ (by simp [he,armNeed])))
    · exact Or.inl (hn _ (by simp [he,armNeed]))
    · have hl := long_valid hs k (r := r) he
      exact Or.inl (hn _ (by simp [he,armNeed,hl]))
  · rw [row_source] at h ⊢
    obtain ⟨j,hj⟩ := h
    by_cases hj' : (v k j).1 = true
    · left
      exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,by
        rw [sideNeed, if_pos (show ∃ a, (v k a).1 = true from ⟨j,hj'⟩)]
        exact mem_singleton_self _⟩)
    · have hu := (mem_filter.mp hj).2
      rcases hv : (v k j).2 with _ | b
      · simp [selected,hj',hv] at hu
      · exact Or.inr (Or.inr ⟨b,j,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)

theorem free_degree (hs : s ∈ sources d t) (hr : 1 ≤ R) (hg : 1 ≤ g)
    (hp : ∀ i ∈ P, i ≤ t) (h0 : 0 ∈ P)
    (hi : Interval g t (support R s ∪ P) z) (hf : Disjoint P (Icc z.1 z.2)) :
    1 ≤ (freeWord R s z).deg := by
  have hu : ∀ i ∈ support R s ∪ P, i ≤ t :=
    fun i h => (mem_union.mp h).elim (support_bound hs i) (hp i)
  have he : z.2 ∈ Icc z.1 z.2 := mem_Icc.mpr ⟨hi.ord,le_rfl⟩
  have hn : z.2 ∉ P := fun h => disjoint_left.mp hf h he
  have hx := (mem_union.mp (hi.ends hu).2).resolve_right hn
  obtain ⟨k,hk,hk'⟩ : ∃ k : Fin t, z.2 = k.val ∧ Used s k := by
    rcases (support_next hs hx).2 with h | h | h
    · exact (hn (h.symm ▸ h0)).elim
    · exact (hi.succ (closed (mem_union_left _ h) (support_bound hs _ h))).elim
    · exact h
  let bts := (raw R s).filter fun q => q - R ∈ Icc z.1 z.2
  have pay (i : ℕ) (h : i ∈ s.need) (hki : k.val ≤ i) (hik : i ≤ k.val+1) :
      1 ≤ bts.card := by
    have hq : i + R - 1 ∈ raw R s :=
      mem_biUnion.mpr ⟨i,h,mem_Ico.mpr ⟨by omega,by omega⟩⟩
    have hm : i+R-1-R ∈ support R s := mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_image.mpr ⟨_,hq,rfl⟩)))
    have h₁ := hi.ord
    exact card_pos.mpr ⟨_,mem_filter.mpr ⟨hq,hi.gap hu (mem_union_left _ hm) ⟨by omega,by omega⟩⟩⟩
  let own := univ.filter fun j : Fin t => j.val ∈ Icc z.1 z.2
  let a := fun b => ∑ j ∈ own, (axisLabels (row s j) b).card
  change 1 ≤ bts.card + a false + a true
  rcases used_charge hs hk' with h | h | ⟨b,hb⟩
  · have := pay _ h le_rfl (by omega)
    omega
  · have := pay _ h (by omega) le_rfl
    omega
  · have hn' : k ∈ own := mem_filter.mpr ⟨mem_univ _,hk ▸ he⟩
    have hv : 1 ≤ a b := (card_pos.mpr hb).trans_le
      (single_le_sum (f := fun j => (axisLabels (row s j) b).card) (fun _ _ => Nat.zero_le _) hn')
    cases b <;> omega

theorem spans_separated (hu : ∀ i ∈ support R s ∪ P, i ≤ t) (g : ℕ) :
    (spans g t (support R s ∪ P)).Pairwise (fun x y => x.2 + g < y.1) := by
  have h : (spans g t (support R s ∪ P)).Pairwise (fun x y => x.1 < y.1) := by
    unfold spans
    rw [List.pairwise_map]
    exact (runStarts _).sortedLT_sort.pairwise
  refine List.Pairwise.imp_of_mem ?_ h
  intro a b ha hb hab
  have ia := mem_spans.mp ha
  have ib := mem_spans.mp hb
  by_contra hn
  have he := ia.gap hu (ib.ends hu).1 ⟨by omega, by omega⟩
  have e := ia.unique ib he (mem_Icc.mpr ⟨le_rfl,ib.ord⟩)
  exact ne_of_lt hab (congrArg Prod.fst e)

private theorem gap_map (R g : ℕ) (s : Source d t) (P : Finset ℕ) :
    ∀ l : List D2.Span, l.Pairwise (fun x y => x.2 + g < y.1) →
      GapRule g (l.map (item R s P))
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    rw [List.pairwise_cons] at h
    refine ⟨?_,gap_map R g s P (b :: l) h.2⟩
    change (item R s P a).hi + g < (item R s P b).lo
    unfold item
    split_ifs <;> exact h.1 _ List.mem_cons_self

theorem initial_ok (hs : s ∈ sources d t) (hr : 1 ≤ R) (hg : 1 ≤ g)
    (hp : ∀ i ∈ P, i ≤ t) (h0 : 0 ∈ P) (ht : t ∈ P) :
    InitOK g (t+1) ((spans g t (support R s ∪ P)).map (item R s P)) := by
  have hu : ∀ i ∈ support R s ∪ P, i ≤ t :=
    fun i h => (mem_union.mp h).elim (support_bound hs i) (hp i)
  have hw := spans_separated hu g
  obtain ⟨u,hu',h₁⟩ := exists_interval (g := g) (t := t) (U := support R s ∪ P)
    (closed (mem_union_right _ h0) (Nat.zero_le _))
  obtain ⟨v,hv',h₂⟩ := exists_interval (g := g) (t := t) (U := support R s ∪ P)
    (closed (mem_union_right _ ht) le_rfl)
  refine ⟨⟨u.1,u.2,?_⟩,⟨v.1,v.2,?_⟩,gap_map _ _ _ _ _ hw,?_⟩
  · have hh : (spans g t (support R s ∪ P)).head? = some u := by
      generalize spans g t (support R s ∪ P) = l at hu' hw ⊢
      cases l with
      | nil => contradiction
      | cons a l =>
        rcases List.mem_cons.mp hu' with h | h
        · subst a; rfl
        · have := (List.pairwise_cons.mp hw).1 u h
          have := (mem_Icc.mp h₁).1
          omega
    rw [List.head?_map,hh,Option.map_some,item,if_neg (fun h => disjoint_left.mp h h0 h₁)]
  · have hh : (spans g t (support R s ∪ P)).getLast? = some v := by
      have hl : ∀ a ∈ spans g t (support R s ∪ P), a.1 ≤ t := fun a ha =>
        (mem_spans.mp ha).ord.trans (mem_spans.mp ha).le
      generalize spans g t (support R s ∪ P) = l at hv' hw hl ⊢
      cases h : l.getLast? with
      | none => rw [List.getLast?_eq_none_iff] at h; subst l; contradiction
      | some a =>
        obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp h
        rcases List.mem_append.mp hv' with h' | h'
        · have := (List.pairwise_append.mp hw).2.2 v h' a (by simp)
          have := hl a (by simp)
          have := (mem_Icc.mp h₂).2
          omega
        · rw [List.mem_singleton.mp h']
    rw [List.getLast?_map,hh,Option.map_some,item,if_neg (fun h => disjoint_left.mp h ht h₂)]
  · intro it hit
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hit
    have he := mem_spans.mp ha
    unfold item
    split
    · rename_i hf
      have hdeg := free_degree hs hr hg hp h0 he hf
      have hlen : (freeWord R s a).osp ≤ t+1 := by
        change a.2+1-a.1 ≤ _
        have := he.le
        omega
      refine ⟨rfl,he.ord,rfl,hdeg,hlen.trans (Nat.le_mul_of_pos_right _ hdeg),
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
      change (∃ x : Side d, x.piv = a.2 ∧ lastState s a.2 = .U1 x) ∨
        lastState s a.2 = .U2 a.2 .F
      unfold lastState
      split
      · dsimp only
        split
        · exact Or.inl ⟨_,rfl,rfl⟩
        · exact Or.inr rfl
      · exact Or.inr rfl
    · exact ⟨he.ord,rfl⟩

end Init

end CritFPTAS.CA1V2J.P3
end
