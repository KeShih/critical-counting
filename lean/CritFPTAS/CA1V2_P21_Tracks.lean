import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Matching
import CritFPTAS.CA1V2_P7_Restriction
import CritFPTAS.CA1V2_P7_Frontier
import CritFPTAS.CA1V2_P4
import CritFPTAS.CA1V2_P3_Setup

/-!
# CA-1 v2, P21 (altAgy). Initial `Tracks` for restricted replays

Proves `tracks_initial`: under `P7.Shuffle.Covers bs (beginReplay g R P s)` and
separated block spans, the restricted initial work list tracks the global
initial work list on every block `b ∈ bs`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P21.altAgy
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 P3 P3.Barrier
open P7.Shuffle (Tracks visible face)
open P7.Shuffle.Sequence (pack pack_cons)
open private P4.region P4.Apart P4.Has P4.apart_spans P4.contains_of_cover
  P4.cover_spans P4.restrict_raw P4.restricted from CritFPTAS.CA1V2_P4

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d t : ℕ}

private lemma in_piece_local {s : Source d t} {z : D2.Span} {i : Fin t}
    (hi : i.val ∈ P4.region z) :
    (D4.restrictSource s z).transition i = s.transition i ∧
    D2.row (D4.restrictSource s z) i = D2.row s i ∧
    (i ∈ (D4.restrictSource s z).centered ↔ i ∈ s.centered) := by
  have h1 : D4.inside z i.val = true := decide_eq_true (mem_Icc.mp hi)
  simp only [D4.restrictSource, D2.row_source, h1, ↓reduceIte]
  simp [D2.source, D4.inside, mem_Icc.mp hi]

private lemma mem_ite_singleton {p : Prop} [Decidable p] {a i : ℕ} :
    i ∈ (if p then ({a} : Finset ℕ) else ∅) ↔ p ∧ i = a := by
  by_cases h : p <;> simp [h]

private lemma restrictSource_initial {s : Source d t} {z : D2.Span} :
    (D4.restrictSource s z).initial = (s.initial && D4.inside z 0) := rfl

private lemma restrictSource_transition {s : Source d t} {z : D2.Span} (k : Fin t) :
    (D4.restrictSource s z).transition k =
      if D4.inside z k.val then s.transition k else none := rfl

private lemma support_restrict {g R : ℕ} {s : Source d t} {xs : List D2.Span} {z : D2.Span}
    (hs : s ∈ sources d t) (hg : 1 ≤ g)
    (h : xs.Pairwise (P4.Apart g)) (hc : ∀ i ∈ D2.support R s, P4.Has xs i) (hz : z ∈ xs) :
    D2.support R (D4.restrictSource s z) = (D2.support R s).filter (fun i => i ∈ P4.region z) := by
  have hraw := P4.restrict_raw hs hg h hc hz
  ext i
  simp only [D2.support, mem_union, mem_filter, mem_image, mem_biUnion, mem_univ, true_and,
    mem_ite_singleton]
  have h0 : i ∈ D2.optional (D4.restrictSource s z).initial 0 ↔
      i ∈ D2.optional s.initial 0 ∧ i ∈ P4.region z := by
    rw [restrictSource_initial]
    cases hs0 : s.initial
    · simp [D2.optional]
    · by_cases hiz : 0 ∈ P4.region z
      · have hin : D4.inside z 0 = true := decide_eq_true (mem_Icc.mp hiz)
        by_cases hi : i = 0
        · subst i; simp [D2.optional, hin, hiz]
        · simp [D2.optional, hin, hi, hiz]
      · have hin : D4.inside z 0 = false := decide_eq_false (fun h => hiz (mem_Icc.mpr h))
        by_cases hi : i = 0
        · subst i; simp [D2.optional, hin, hiz]
        · simp [D2.optional, hin, hi, hiz]
  have h1 : (∃ a ∈ D2.raw R (D4.restrictSource s z), a - R = i) ↔
      (∃ a ∈ D2.raw R s, a - R = i) ∧ i ∈ P4.region z := by
    rw [hraw]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨ha, har⟩ := mem_filter.mp ha
      exact ⟨⟨a, ha, rfl⟩, har⟩
    · rintro ⟨⟨a, ha, rfl⟩, har⟩
      exact ⟨a, mem_filter.mpr ⟨ha, har⟩, rfl⟩
  have h2 : (∃ k : Fin t, i ∈ D2.armSites k.val ((D4.restrictSource s z).transition k)) ↔
      (∃ k : Fin t, i ∈ D2.armSites k.val (s.transition k)) ∧ i ∈ P4.region z := by
    have harm (k : Fin t) (hi : i ∈ D2.armSites k.val (s.transition k)) :
        k.val ∈ P4.region z ↔ i ∈ P4.region z := by
      have hsub : Icc i k.val ⊆ D2.armSites k.val (s.transition k) := by
        cases ht : s.transition k with
        | none => rw [ht] at hi; simp [D2.armSites] at hi
        | some e =>
          rw [ht] at hi
          match e with
          | 0 | 1 =>
            simp only [D2.armSites, mem_singleton] at hi
            subst hi; intro j hj; simp [D2.armSites, le_antisymm (mem_Icc.mp hj).2 (mem_Icc.mp hj).1]
          | r + 2 =>
            intro j hj
            simp only [D2.armSites, mem_Icc] at hi hj ⊢
            exact ⟨hi.1.trans hj.1, hj.2⟩
      have hik : i ≤ k.val := by
        cases ht : s.transition k with
        | none => rw [ht] at hi; simp [D2.armSites] at hi
        | some e =>
          rw [ht] at hi
          match e with
          | 0 | 1 => simp only [D2.armSites, mem_singleton] at hi; exact hi.le
          | r + 2 => exact (mem_Icc.mp hi).2
      have hall : ∀ j ∈ P4.region (i, k.val), P4.Has xs j := fun j hj =>
        hc j (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, hsub hj⟩)))
      constructor
      · intro hk
        have hh := P4.contains_of_cover hg h hz hk (u := (i, k.val)) (mem_Icc.mpr ⟨hik, le_rfl⟩) hall
        exact mem_Icc.mpr ⟨hh.1, hik.trans hh.2⟩
      · intro hi'
        have hh := P4.contains_of_cover hg h hz hi' (u := (i, k.val)) (mem_Icc.mpr ⟨le_rfl, hik⟩) hall
        exact mem_Icc.mpr ⟨hh.1.trans hik, hh.2⟩
    constructor
    · rintro ⟨k, hk⟩
      rw [restrictSource_transition] at hk
      by_cases hkz : k.val ∈ P4.region z
      · have hin : D4.inside z k.val = true := decide_eq_true (mem_Icc.mp hkz)
        rw [hin, if_pos rfl] at hk
        exact ⟨⟨k, hk⟩, (harm k hk).mp hkz⟩
      · have hnin : D4.inside z k.val = false := decide_eq_false (fun h => hkz (mem_Icc.mpr h))
        rw [hnin] at hk; simp [D2.armSites] at hk
    · rintro ⟨⟨k, hk⟩, hiz⟩
      have hkz : k.val ∈ P4.region z := (harm k hk).mpr hiz
      have hin : D4.inside z k.val = true := decide_eq_true (mem_Icc.mp hkz)
      refine ⟨k, ?_⟩
      rw [restrictSource_transition, hin, if_pos rfl]
      exact hk
  have h3 : (∃ k : Fin t, (D2.labels (D2.row (D4.restrictSource s z) k)).Nonempty ∧ i = k.val) ↔
      (∃ k : Fin t, (D2.labels (D2.row s k)).Nonempty ∧ i = k.val) ∧ i ∈ P4.region z := by
    constructor
    · rintro ⟨k, hne, rfl⟩
      by_cases hkz : k.val ∈ P4.region z
      · rw [(in_piece_local hkz).2.1] at hne
        exact ⟨⟨k, hne, rfl⟩, hkz⟩
      · have hrow : D2.row (D4.restrictSource s z) k = fun _ => (false, none) := by
          have hnin : D4.inside z k.val = false := decide_eq_false (fun h => hkz (mem_Icc.mpr h))
          unfold D4.restrictSource
          rw [row_source]
          simp [hnin]
        rw [hrow] at hne
        rcases hne with ⟨j, hj⟩
        simp [D2.labels, D2.selected] at hj
    · rintro ⟨⟨k, hne, rfl⟩, hkz⟩
      refine ⟨k, ?_, rfl⟩
      rw [(in_piece_local hkz).2.1]
      exact hne
  rw [h0, h1, h2, h3]
  constructor
  · rintro (((⟨h, hz⟩ | ⟨h, hz⟩) | ⟨h, hz⟩) | ⟨h, hz⟩)
    · exact ⟨Or.inl (Or.inl (Or.inl h)), hz⟩
    · exact ⟨Or.inl (Or.inl (Or.inr h)), hz⟩
    · exact ⟨Or.inl (Or.inr h), hz⟩
    · exact ⟨Or.inr h, hz⟩
  · rintro ⟨(((h | h) | h) | h), hz⟩
    · exact Or.inl (Or.inl (Or.inl ⟨h, hz⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h, hz⟩))
    · exact Or.inl (Or.inr ⟨h, hz⟩)
    · exact Or.inr ⟨h, hz⟩

private lemma freeWord_restrict {g R : ℕ} {s : Source d t} {xs : List D2.Span} {z u : D2.Span}
    (hs : s ∈ sources d t) (hg : 1 ≤ g)
    (h : xs.Pairwise (P4.Apart g)) (hc : ∀ i ∈ D2.support R s, P4.Has xs i) (hz : z ∈ xs)
    (hu : P4.region u ⊆ P4.region z) (hord : u.1 ≤ u.2) :
    D2.freeWord R (D4.restrictSource s z) u = D2.freeWord R s u := by
  have hdeg := (P4.restricted hs hg h hc hz).2 u hu
  have hlast : D2.lastState (D4.restrictSource s z) u.2 = D2.lastState s u.2 := by
    unfold D2.lastState
    split
    · rename_i hlt
      have hu2 : (⟨u.2, hlt⟩ : Fin t).val ∈ P4.region z := hu (mem_Icc.mpr ⟨hord, le_rfl⟩)
      simp only [(in_piece_local (s := s) hu2).2.1]
    · rfl
  have hmrk : (∃ k ∈ (D4.restrictSource s z).centered, k.val ∈ Icc u.1 u.2) ↔
      (∃ k ∈ s.centered, k.val ∈ Icc u.1 u.2) := by
    apply exists_congr
    intro k
    constructor
    · rintro ⟨hk, hku⟩
      exact ⟨((in_piece_local (s := s) (hu hku)).2.2).mp hk, hku⟩
    · rintro ⟨hk, hku⟩
      exact ⟨((in_piece_local (s := s) (hu hku)).2.2).mpr hk, hku⟩
  unfold D2.freeWord
  simp only [hdeg, hlast, hmrk]

private lemma covers_support {g R : ℕ} {P : Finset ℕ} {s : Source d t} {bs : List (D4.Block d)}
    (hs : s ∈ sources d t) (hg : 1 ≤ g) (hP : ∀ i ∈ P, i ≤ t)
    (hc : P7.Shuffle.Covers bs (D2.beginReplay g R P s)) :
    ∀ i ∈ D2.support R s, P4.Has (bs.map D4.Block.span) i := by
  intro i hi
  let S := insert 0 (insert t P)
  have hS : ∀ j ∈ S, j ≤ t := by
    intro j hj
    simp only [S, mem_insert] at hj
    rcases hj with rfl | rfl | hj
    · exact Nat.zero_le _
    · exact le_rfl
    · exact hP j hj
  have hU : ∀ j ∈ D2.support R s, j ≤ t := P3.support_bound hs
  obtain ⟨z, hz, hiz⟩ := P3.Cut.containing_span (mem_union_left S hi) (hU i hi) g
  by_cases hdisj : Disjoint S (Icc z.1 z.2)
  · have hdisj' : Disjoint (insert 0 (insert t P)) (Icc z.1 z.2) := hdisj
    have hmem : Item.wd (D2.freeWord R s z) ∈ (D2.beginReplay g R P s).work :=
      List.mem_map.mpr ⟨z, hz, by simp only [D2.item, if_pos hdisj']⟩
    exact hc.free _ hmem i hiz
  · have hmemU : i ∈ insert 0 (insert t (D2.support R s)) := by simp [hi]
    obtain ⟨a, ha, hia⟩ := P3.Cut.containing_span hmemU (hU i hi) g
    have hU0 : ∀ j ∈ insert 0 (insert t (D2.support R s)), j ≤ t := by
      intro j hj; simp only [mem_insert] at hj
      rcases hj with rfl | rfl | hj
      · exact Nat.zero_le _
      · exact le_rfl
      · exact hU j hj
    have hwit : (witOf g S a).isSome := by
      by_contra hnone
      have hfree := (P3.free_iff hg hU0 hS).mpr ⟨ha, by simpa using hnone⟩
      have heqU : insert 0 (insert t (D2.support R s)) ∪ S = D2.support R s ∪ S := by
        ext j; simp [S]
      rw [heqU] at hfree
      have heq := (P3.mem_spans.mp hfree.1).unique (P3.mem_spans.mp hz) hia hiz
      exact hdisj (heq ▸ hfree.2)
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hwit
    have hfix : a ∈ D2.fixedSpans g t S (D2.support R s) :=
      List.mem_filter.mpr ⟨ha, by simp [ho]⟩
    have hndisj : ¬ Disjoint (D2.support R s) (Icc a.1 a.2) :=
      Finset.not_disjoint_iff.mpr ⟨i, hi, hia⟩
    have hpaid : P4.Has (D2.beginReplay g R P s).walls i := by
      change P4.Has (D2.paidWalls g t S (D2.support R s) (D2.fixedSpans g t S (D2.support R s))) i
      unfold D2.paidWalls
      apply P4.cover_spans g _ (hU i hi)
      refine mem_biUnion.mpr ⟨a, List.mem_toFinset.mpr hfix, ?_⟩
      rw [if_neg hndisj, ho]
      rw [mem_Icc] at hia ⊢
      exact ⟨(min_le_left _ _).trans hia.1, hia.2.trans (le_max_left _ _)⟩
    exact hc.paid i hpaid

private lemma mono_closeSet {g t : ℕ} {A B : Finset ℕ} (h : A ⊆ B) :
    D2.closeSet g t A ⊆ D2.closeSet g t B := by
  intro i hi
  obtain ⟨hi, a, ha, b, hb, hab⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, a, h ha, b, h hb, hab⟩

private lemma free_span_iff {g R : ℕ} {P : Finset ℕ} {s : Source d t}
    {bs : List (D4.Block d)} {b : D4.Block d}
    (hs : s ∈ sources d t) (hg : 1 ≤ g) (hP : ∀ i ∈ P, i ≤ t)
    (hsep : (bs.map D4.Block.span).Pairwise (P4.Apart g)) (hb : b ∈ bs)
    (hc : P7.Shuffle.Covers bs (D2.beginReplay g R P s))
    (z : D2.Span) :
    let S := insert 0 (insert t P)
    let S' := insert 0 (insert t (S.filter fun i => D4.inside b.span i))
    let U := D2.support R s ∪ S
    let U' := D2.support R (D4.restrictSource s b.span) ∪ S'
    (z ∈ D2.spans g t U ∧ Disjoint S (Icc z.1 z.2) ∧ D4.inside b.span z.1 = true) ↔
    (z ∈ D2.spans g t U' ∧ Disjoint S' (Icc z.1 z.2)) := by
  intro S S' U U'
  have hcov := covers_support hs hg hP hc
  have hsup := support_restrict hs hg hsep hcov (List.mem_map_of_mem hb)
  have hS : ∀ j ∈ S, j ≤ t := by
    intro j hj; simp only [S, mem_insert] at hj
    rcases hj with rfl | rfl | hj
    · exact Nat.zero_le _
    · exact le_rfl
    · exact hP j hj
  have hS'_sub : S' ⊆ S := by
    intro j hj
    simp only [S', mem_insert, mem_filter] at hj
    rcases hj with rfl | rfl | ⟨hj, _⟩
    · simp [S]
    · simp [S]
    · exact hj
  have hS' : ∀ j ∈ S', j ≤ t := fun j hj => hS j (hS'_sub hj)
  have hU_b : ∀ j ∈ D2.support R s, j ≤ t := P3.support_bound hs
  have hU'_b : ∀ j ∈ D2.support R (D4.restrictSource s b.span), j ≤ t := by
    rw [hsup]; intro j hj; exact hU_b j (mem_filter.mp hj).1
  have hsub_sup : D2.support R (D4.restrictSource s b.span) ⊆ D2.support R s := by
    rw [hsup]; exact filter_subset _ _
  have hfwd : ∀ a, a ∈ D2.spans g t U → Disjoint S (Icc a.1 a.2) → D4.inside b.span a.1 = true →
      a ∈ D2.spans g t U' ∧ Disjoint S' (Icc a.1 a.2) := by
    intro a ha hdisj hin
    have hdisj0 : Disjoint (insert 0 (insert t P)) (Icc a.1 a.2) := hdisj
    have hmem_wd : Item.wd (D2.freeWord R s a) ∈ (D2.beginReplay g R P s).work :=
      List.mem_map.mpr ⟨a, ha, by simp only [D2.item, if_pos hdisj0]⟩
    have ha_ord : a.1 ≤ a.2 := (P3.mem_spans.mp ha).ord
    have ha_in : P4.region a ⊆ P4.region b.span := by
      have hh := P4.contains_of_cover hg hsep (List.mem_map_of_mem hb)
        (mem_Icc.mpr (of_decide_eq_true hin)) (mem_Icc.mpr ⟨le_rfl, ha_ord⟩) (hc.free _ hmem_wd)
      exact Icc_subset_Icc hh.1 hh.2
    obtain ⟨has, hnw⟩ := (P3.free_iff hg hU_b hS).mp ⟨ha, hdisj⟩
    have hai : P3.Interval g t (D2.support R s) a := P3.mem_spans.mp has
    have hai' : P3.Interval g t (D2.support R (D4.restrictSource s b.span)) a := by
      refine ⟨hai.ord, ?_,
        hai.pred.imp_right (fun hn hx => hn (mono_closeSet hsub_sup hx)),
        fun hx => hai.succ (mono_closeSet hsub_sup hx)⟩
      intro i hi
      obtain ⟨hi_r, p1, hp1, p2, hp2, h1, h2, h3⟩ := mem_filter.mp (hai.fill hi)
      have hct := hai.contains hi (mem_Icc.mpr ⟨h1, h2⟩) (fun j hj =>
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hj).2.trans (hU_b p2 hp2))),
          p1, hp1, p2, hp2, (mem_Icc.mp hj).1, (mem_Icc.mp hj).2, h3⟩)
      have hp1' : p1 ∈ D2.support R (D4.restrictSource s b.span) := by
        rw [hsup]
        exact mem_filter.mpr ⟨hp1, ha_in (mem_Icc.mpr ⟨hct.1, (h1.trans h2).trans hct.2⟩)⟩
      have hp2' : p2 ∈ D2.support R (D4.restrictSource s b.span) := by
        rw [hsup]
        exact mem_filter.mpr ⟨hp2, ha_in (mem_Icc.mpr ⟨hct.1.trans (h1.trans h2), hct.2⟩)⟩
      exact mem_filter.mpr ⟨hi_r, p1, hp1', p2, hp2', h1, h2, h3⟩
    have hnw' : ¬ (witOf g S' a).isSome := by
      intro hsome
      apply hnw
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hsome
      unfold witOf at ho ⊢
      split at ho
      · rename_i hex
        obtain ⟨j, hj⟩ := hex
        have hj' : (S.filter (InEnl g a)).Nonempty :=
          ⟨j, mem_filter.mpr ⟨hS'_sub (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩⟩
        simp [hj']
      · contradiction
    exact (P3.free_iff hg hU'_b hS').mpr ⟨P3.mem_spans.mpr hai', hnw'⟩
  constructor
  · rintro ⟨hz, hdisj, hin⟩
    exact hfwd z hz hdisj hin
  · rintro ⟨hz', hdisj'⟩
    obtain ⟨hzs', hnw'⟩ := (P3.free_iff hg hU'_b hS').mp ⟨hz', hdisj'⟩
    have hzi' : P3.Interval g t (D2.support R (D4.restrictSource s b.span)) z := P3.mem_spans.mp hzs'
    obtain ⟨hz1, hz2⟩ := hzi'.ends hU'_b
    rw [hsup, mem_filter] at hz1 hz2
    have hzin : D4.inside b.span z.1 = true := decide_eq_true (mem_Icc.mp hz1.2)
    have hU0_b : ∀ j ∈ insert 0 (insert t (D2.support R s)), j ≤ t := by
      intro j hj; simp only [mem_insert] at hj
      rcases hj with rfl | rfl | hj
      · exact Nat.zero_le _
      · exact le_rfl
      · exact hU_b j hj
    obtain ⟨a, ha, haz1⟩ := P3.Cut.containing_span
      (show z.1 ∈ insert 0 (insert t (D2.support R s)) by simp [hz1.1]) (hU_b z.1 hz1.1) g
    have hai : P3.Interval g t (insert 0 (insert t (D2.support R s))) a := P3.mem_spans.mp ha
    have hnw_a : ¬ (witOf g S a).isSome := by
      intro hsome
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hsome
      have ho_spec : o ∈ S ∧ InEnl g a o := by
        unfold witOf at ho
        split at ho
        · rename_i hex
          have hmin := Finset.min'_mem (S.filter (InEnl g a)) hex
          rw [Option.some.inj ho] at hmin
          exact mem_filter.mp hmin
        · contradiction
      have hfix : a ∈ D2.fixedSpans g t S (D2.support R s) :=
        List.mem_filter.mpr ⟨ha, by simp [ho]⟩
      have hndisj : ¬ Disjoint (D2.support R s) (Icc a.1 a.2) :=
        Finset.not_disjoint_iff.mpr ⟨z.1, hz1.1, haz1⟩
      have hall_paid : ∀ j ∈ P4.region (min a.1 o, max a.2 o), P4.Has (bs.map D4.Block.span) j := by
        intro j hj
        apply hc.paid j
        change P4.Has (D2.paidWalls g t S (D2.support R s) (D2.fixedSpans g t S (D2.support R s))) j
        unfold D2.paidWalls
        have hjt : j ≤ t := by
          have := (mem_Icc.mp hj).2
          have := hai.le
          have := hS o ho_spec.1
          omega
        apply P4.cover_spans g _ hjt
        refine mem_biUnion.mpr ⟨a, List.mem_toFinset.mpr hfix, ?_⟩
        rw [if_neg hndisj, ho]
        exact hj
      have hz1_in_m : z.1 ∈ P4.region (min a.1 o, max a.2 o) := by
        rw [mem_Icc] at haz1 ⊢
        exact ⟨(min_le_left _ _).trans haz1.1, haz1.2.trans (le_max_left _ _)⟩
      have hsub_b := P4.contains_of_cover hg hsep (List.mem_map_of_mem hb) hz1.2 hz1_in_m hall_paid
      have ho_in_b : o ∈ P4.region b.span := by
        rw [mem_Icc]
        exact ⟨hsub_b.1.trans (min_le_right _ _), (le_max_right _ _).trans hsub_b.2⟩
      have ho_S' : o ∈ S' := mem_insert_of_mem (mem_insert_of_mem
        (mem_filter.mpr ⟨ho_spec.1, decide_eq_true (mem_Icc.mp ho_in_b)⟩))
      have toU' : ∀ q ∈ insert 0 (insert t (D2.support R s)), a.1 ≤ q → q ≤ a.2 → q ∈ U' := by
        intro q hq hq1 hq2
        simp only [mem_insert] at hq
        rcases hq with rfl | rfl | hq
        · exact mem_union_right _ (mem_insert_self 0 _)
        · exact mem_union_right _ (mem_insert_of_mem (mem_insert_self q _))
        · apply mem_union_left
          rw [hsup]
          exact mem_filter.mpr ⟨hq, mem_Icc.mpr
            ⟨hsub_b.1.trans ((min_le_left _ _).trans hq1), hq2.trans ((le_max_left _ _).trans hsub_b.2)⟩⟩
      have ha_closeU' : Icc a.1 a.2 ⊆ D2.closeSet g t U' := by
        intro j hj
        obtain ⟨hj_r, p1, hp1, p2, hp2, h1, h2, h3⟩ := mem_filter.mp (hai.fill hj)
        have hct := hai.contains hj (mem_Icc.mpr ⟨h1, h2⟩) (fun q hq =>
          mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hq).2.trans (hU0_b p2 hp2))),
            p1, hp1, p2, hp2, (mem_Icc.mp hq).1, (mem_Icc.mp hq).2, h3⟩)
        exact mem_filter.mpr ⟨hj_r, p1, toU' p1 hp1 hct.1 ((h1.trans h2).trans hct.2),
          p2, toU' p2 hp2 (hct.1.trans (h1.trans h2)) hct.2, h1, h2, h3⟩
      have hmo_closeU' : Icc (min a.1 o) (max a.2 o) ⊆ D2.closeSet g t U' := by
        obtain ⟨ha1, ha2⟩ := hai.ends hU0_b
        have ha1' : a.1 ∈ U' := toU' a.1 ha1 le_rfl hai.ord
        have ha2' : a.2 ∈ U' := toU' a.2 ha2 hai.ord le_rfl
        intro j hj
        rw [mem_Icc] at hj
        by_cases hja : j ∈ Icc a.1 a.2
        · exact ha_closeU' hja
        · rw [mem_Icc] at hja
          have hjt : j ≤ t := by
            have := hai.le; have := hS o ho_spec.1; omega
          rcases lt_or_ge j a.1 with hlt | hge
          · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hjt),
              o, mem_union_right _ ho_S', a.1, ha1', by omega, hlt.le, ho_spec.2.1⟩
          · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hjt),
              a.2, ha2', o, mem_union_right _ ho_S', by omega, by omega, ho_spec.2.2⟩
      have hct := (P3.mem_spans.mp hz').contains (mem_Icc.mpr ⟨le_rfl, hzi'.ord⟩) hz1_in_m hmo_closeU'
      have ho_in_z : o ∈ Icc z.1 z.2 :=
        mem_Icc.mpr ⟨hct.1.trans (min_le_right _ _), (le_max_right _ _).trans hct.2⟩
      exact disjoint_left.mp hdisj' ho_S' ho_in_z
    have ha_free := (P3.free_iff hg hU0_b hS).mpr ⟨ha, hnw_a⟩
    have heqU : insert 0 (insert t (D2.support R s)) ∪ S = U := by ext j; simp [U, S]
    rw [heqU] at ha_free
    have ha_in : D4.inside b.span a.1 = true := by
      have hdisj0 : Disjoint (insert 0 (insert t P)) (Icc a.1 a.2) := ha_free.2
      have ha_wd : Item.wd (D2.freeWord R s a) ∈ (D2.beginReplay g R P s).work :=
        List.mem_map.mpr ⟨a, ha_free.1, by simp only [D2.item, if_pos hdisj0]⟩
      have hh := P4.contains_of_cover hg hsep (List.mem_map_of_mem hb) hz1.2 haz1 (hc.free _ ha_wd)
      exact decide_eq_true ⟨hh.1, hai.ord.trans hh.2⟩
    have ha_in_U' : a ∈ D2.spans g t U' := (hfwd a ha_free.1 ha_free.2 ha_in).1
    have hza : z = a := (P3.mem_spans.mp hz').unique (P3.mem_spans.mp ha_in_U')
      (mem_Icc.mpr ⟨le_rfl, hzi'.ord⟩) haz1
    subst hza
    exact ⟨ha_free.1, ha_free.2, hzin⟩

private lemma pack_none_list {α : Type} {xs : List (Option α)} (hne : xs ≠ [])
    (hall : ∀ x ∈ xs, x = none) : pack xs = [none] := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    have hx := hall x List.mem_cons_self
    subst hx
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [pack_cons, ih (by simp) (fun z hz => hall z (List.mem_cons_of_mem _ hz))]
      rfl

private lemma pack_append_some {α : Type} (p : List (Option α)) (u : α) (q : List (Option α))
    (hp : ∀ x ∈ p, x = none) :
    pack (p ++ some u :: q) = (if p = [] then [] else [none]) ++ some u :: pack q := by
  cases p with
  | nil => rfl
  | cons x p =>
    have hx := hp x List.mem_cons_self
    subst hx
    induction p with
    | nil => rfl
    | cons y p ih =>
      have hy := hp y (List.mem_cons_of_mem _ List.mem_cons_self)
      subst hy
      rw [List.cons_append, pack_cons, ih (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · rfl
        · exact hp z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))]
      rfl

private lemma filter_split_first {α : Type} {p : α → Bool} {xs : List α} {a : α} {ks : List α}
    (h : xs.filter p = a :: ks) :
    ∃ pre suf, xs = pre ++ a :: suf ∧ (∀ x ∈ pre, p x = false) ∧ p a = true ∧ suf.filter p = ks := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.filter_cons] at h
    cases hx : p x with
    | true =>
      rw [hx, if_pos rfl] at h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨[], xs, rfl, by simp, hx, rfl⟩
    | false =>
      rw [hx, if_neg Bool.false_ne_true] at h
      obtain ⟨pre, suf, rfl, hpre, ha, hsuf⟩ := ih h
      exact ⟨x :: pre, suf, rfl, fun y hy => (List.mem_cons.mp hy).elim (· ▸ hx) (hpre y), ha, hsuf⟩

private lemma pack_eq_of_spans {α : Type} {zs₁ zs₂ : List D2.Span} {f₁ f₂ : D2.Span → Option α}
    (hs₁ : zs₁.Pairwise fun a b => a.1 < b.1) (hs₂ : zs₂.Pairwise fun a b => a.1 < b.1)
    (hfilt : zs₁.filter (fun z => (f₁ z).isSome) = zs₂.filter (fun z => (f₂ z).isSome))
    (heq : ∀ z ∈ zs₁.filter (fun z => (f₁ z).isSome), f₁ z = f₂ z)
    (hhead₁ : ∃ z ∈ zs₁, ∀ w ∈ zs₁, f₁ w ≠ none → z.1 < w.1)
    (hhead₂ : ∃ z ∈ zs₂, ∀ w ∈ zs₂, f₂ w ≠ none → z.1 < w.1)
    (hlast₁ : ∃ z ∈ zs₁, ∀ w ∈ zs₁, f₁ w ≠ none → w.1 < z.1)
    (hlast₂ : ∃ z ∈ zs₂, ∀ w ∈ zs₂, f₂ w ≠ none → w.1 < z.1)
    (hmid : ∀ a b, a ∈ zs₁.filter (fun z => (f₁ z).isSome) →
      b ∈ zs₁.filter (fun z => (f₁ z).isSome) → a.1 < b.1 →
      ((∃ w ∈ zs₁, a.1 < w.1 ∧ w.1 < b.1) ↔ (∃ w ∈ zs₂, a.1 < w.1 ∧ w.1 < b.1))) :
    pack (zs₁.map f₁) = pack (zs₂.map f₂) := by
  have htail : ∀ (ks : List D2.Span) (t₁ t₂ : List D2.Span),
      t₁.Pairwise (fun a b => a.1 < b.1) → t₂.Pairwise (fun a b => a.1 < b.1) →
      t₁.filter (fun z => (f₁ z).isSome) = ks → t₂.filter (fun z => (f₂ z).isSome) = ks →
      (∀ z ∈ ks, f₁ z = f₂ z) →
      (ks = [] → (t₁ ≠ [] ↔ t₂ ≠ [])) →
      (∀ a ks', ks = a :: ks' → ((∃ w ∈ t₁, w.1 < a.1) ↔ (∃ w ∈ t₂, w.1 < a.1))) →
      (∀ a b, a ∈ ks → b ∈ ks → a.1 < b.1 →
        ((∃ w ∈ t₁, a.1 < w.1 ∧ w.1 < b.1) ↔ (∃ w ∈ t₂, a.1 < w.1 ∧ w.1 < b.1))) →
      (∀ a ∈ ks, (∃ w ∈ t₁, a.1 < w.1) ↔ (∃ w ∈ t₂, a.1 < w.1)) →
      pack (t₁.map f₁) = pack (t₂.map f₂) := by
    intro ks
    induction ks with
    | nil =>
      intro t₁ t₂ _ _ hf₁ hf₂ _ hne _ _ _
      have hall₁ : ∀ x ∈ t₁.map f₁, x = none := by
        intro x hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        have := List.filter_eq_nil_iff.mp hf₁ z hz
        cases h : f₁ z <;> simp [h] at this ⊢
      have hall₂ : ∀ x ∈ t₂.map f₂, x = none := by
        intro x hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        have := List.filter_eq_nil_iff.mp hf₂ z hz
        cases h : f₂ z <;> simp [h] at this ⊢
      by_cases ht₁ : t₁ = []
      · have ht₂ : t₂ = [] := by by_contra h; exact (hne rfl).mpr h ht₁
        subst ht₁ ht₂; rfl
      · have ht₂ : t₂ ≠ [] := (hne rfl).mp ht₁
        rw [pack_none_list (by simp [ht₁]) hall₁, pack_none_list (by simp [ht₂]) hall₂]
    | cons a ks ih =>
      intro t₁ t₂ ht₁ ht₂ hf₁ hf₂ heqk _ hpre hbet hgt
      obtain ⟨p₁, s₁, rfl, hp₁, ha₁, hs₁'⟩ := filter_split_first hf₁
      obtain ⟨p₂, s₂, rfl, hp₂, ha₂, hs₂'⟩ := filter_split_first hf₂
      obtain ⟨u, hu₁⟩ := Option.isSome_iff_exists.mp ha₁
      have hu₂ : f₂ a = some u := (heqk a List.mem_cons_self).symm.trans hu₁
      have hpn₁ : ∀ x ∈ p₁.map f₁, x = none := by
        intro x hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        have hfp := hp₁ z hz
        cases h : f₁ z <;> simp [h] at hfp ⊢
      have hpn₂ : ∀ x ∈ p₂.map f₂, x = none := by
        intro x hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        have hfp := hp₂ z hz
        cases h : f₂ z <;> simp [h] at hfp ⊢
      have hpeq : p₁ = [] ↔ p₂ = [] := by
        have h1 : p₁ ≠ [] ↔ ∃ w ∈ p₁ ++ a :: s₁, w.1 < a.1 := by
          constructor
          · intro hne; obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil p₁ hne
            exact ⟨w, List.mem_append_left _ hw,
              (List.pairwise_append.mp ht₁).2.2 w hw a List.mem_cons_self⟩
          · rintro ⟨w, hw, hlt⟩
            intro he; subst he
            rcases List.mem_cons.mp hw with rfl | hw
            · exact lt_irrefl _ hlt
            · exact lt_asymm hlt ((List.pairwise_cons.mp ht₁).1 w hw)
        have h2 : p₂ ≠ [] ↔ ∃ w ∈ p₂ ++ a :: s₂, w.1 < a.1 := by
          constructor
          · intro hne; obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil p₂ hne
            exact ⟨w, List.mem_append_left _ hw,
              (List.pairwise_append.mp ht₂).2.2 w hw a List.mem_cons_self⟩
          · rintro ⟨w, hw, hlt⟩
            intro he; subst he
            rcases List.mem_cons.mp hw with rfl | hw
            · exact lt_irrefl _ hlt
            · exact lt_asymm hlt ((List.pairwise_cons.mp ht₂).1 w hw)
        rw [← not_iff_not]
        change p₁ ≠ [] ↔ p₂ ≠ []
        rw [h1, h2]
        exact hpre a ks rfl
      have hts₁ := (List.pairwise_cons.mp (List.pairwise_append.mp ht₁).2.1).2
      have hts₂ := (List.pairwise_cons.mp (List.pairwise_append.mp ht₂).2.1).2
      have hgt₁ : ∀ w ∈ s₁, a.1 < w.1 := (List.pairwise_cons.mp (List.pairwise_append.mp ht₁).2.1).1
      have hgt₂ : ∀ w ∈ s₂, a.1 < w.1 := (List.pairwise_cons.mp (List.pairwise_append.mp ht₂).2.1).1
      have hle₁ : ∀ w ∈ p₁, w.1 < a.1 := fun w hw =>
        (List.pairwise_append.mp ht₁).2.2 w hw a List.mem_cons_self
      have hle₂ : ∀ w ∈ p₂, w.1 < a.1 := fun w hw =>
        (List.pairwise_append.mp ht₂).2.2 w hw a List.mem_cons_self
      rw [List.map_append, List.map_cons, hu₁, pack_append_some _ _ _ hpn₁,
        List.map_append, List.map_cons, hu₂, pack_append_some _ _ _ hpn₂]
      have hif : (if p₁.map f₁ = [] then ([] : List (Option α)) else [none]) =
          (if p₂.map f₂ = [] then [] else [none]) := by
        simp [hpeq]
      rw [hif]
      congr 2
      apply ih s₁ s₂ hts₁ hts₂ hs₁' hs₂'
        (fun z hz => heqk z (List.mem_cons_of_mem _ hz))
      · intro _
        have h1 : s₁ ≠ [] ↔ ∃ w ∈ p₁ ++ a :: s₁, a.1 < w.1 := by
          constructor
          · intro hne; obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil s₁ hne
            exact ⟨w, List.mem_append_right _ (List.mem_cons_of_mem _ hw), hgt₁ w hw⟩
          · rintro ⟨w, hw, hlt⟩; intro he; subst he
            rcases List.mem_append.mp hw with hw | hw
            · exact lt_asymm hlt (hle₁ w hw)
            · rcases List.mem_cons.mp hw with rfl | hw
              · exact lt_irrefl _ hlt
              · cases hw
        have h2 : s₂ ≠ [] ↔ ∃ w ∈ p₂ ++ a :: s₂, a.1 < w.1 := by
          constructor
          · intro hne; obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil s₂ hne
            exact ⟨w, List.mem_append_right _ (List.mem_cons_of_mem _ hw), hgt₂ w hw⟩
          · rintro ⟨w, hw, hlt⟩; intro he; subst he
            rcases List.mem_append.mp hw with hw | hw
            · exact lt_asymm hlt (hle₂ w hw)
            · rcases List.mem_cons.mp hw with rfl | hw
              · exact lt_irrefl _ hlt
              · cases hw
        rw [h1, h2]
        exact hgt a List.mem_cons_self
      · intro b ks' hks
        have hb_mem : b ∈ s₁ := by
          have : b ∈ s₁.filter (fun z => (f₁ z).isSome) := by rw [hs₁', hks]; simp
          exact (List.mem_filter.mp this).1
        have hab : a.1 < b.1 := hgt₁ b hb_mem
        have h1 : (∃ w ∈ s₁, w.1 < b.1) ↔ ∃ w ∈ p₁ ++ a :: s₁, a.1 < w.1 ∧ w.1 < b.1 := by
          constructor
          · rintro ⟨w, hw, hlt⟩
            exact ⟨w, List.mem_append_right _ (List.mem_cons_of_mem _ hw), hgt₁ w hw, hlt⟩
          · rintro ⟨w, hw, hw1, hw2⟩
            rcases List.mem_append.mp hw with hw | hw
            · exact (lt_asymm hw1 (hle₁ w hw)).elim
            · rcases List.mem_cons.mp hw with rfl | hw
              · exact (lt_irrefl _ hw1).elim
              · exact ⟨w, hw, hw2⟩
        have h2 : (∃ w ∈ s₂, w.1 < b.1) ↔ ∃ w ∈ p₂ ++ a :: s₂, a.1 < w.1 ∧ w.1 < b.1 := by
          constructor
          · rintro ⟨w, hw, hlt⟩
            exact ⟨w, List.mem_append_right _ (List.mem_cons_of_mem _ hw), hgt₂ w hw, hlt⟩
          · rintro ⟨w, hw, hw1, hw2⟩
            rcases List.mem_append.mp hw with hw | hw
            · exact (lt_asymm hw1 (hle₂ w hw)).elim
            · rcases List.mem_cons.mp hw with rfl | hw
              · exact (lt_irrefl _ hw1).elim
              · exact ⟨w, hw, hw2⟩
        rw [h1, h2]
        exact hbet a b List.mem_cons_self (List.mem_cons_of_mem _ (by rw [hks]; simp)) hab
      · intro b c hb hc hbc
        have hb_gt : a.1 < b.1 := hgt₁ b (List.mem_filter.mp (hs₁'.symm ▸ hb)).1
        have h1 : (∃ w ∈ s₁, b.1 < w.1 ∧ w.1 < c.1) ↔
            ∃ w ∈ p₁ ++ a :: s₁, b.1 < w.1 ∧ w.1 < c.1 := by
          constructor
          · rintro ⟨w, hw, hw1, hw2⟩
            exact ⟨w, List.mem_append_right _ (List.mem_cons_of_mem _ hw), hw1, hw2⟩
          · rintro ⟨w, hw, hw1, hw2⟩
            rcases List.mem_append.mp hw with hw | hw
            · exact (lt_asymm (hb_gt.trans hw1) (hle₁ w hw)).elim
            · rcases List.mem_cons.mp hw with rfl | hw
              · exact (lt_asymm hb_gt hw1).elim
              · exact ⟨w, hw, hw1, hw2⟩
        have h2 : (∃ w ∈ s₂, b.1 < w.1 ∧ w.1 < c.1) ↔
            ∃ w ∈ p₂ ++ a :: s₂, b.1 < w.1 ∧ w.1 < c.1 := by
          constructor
          · rintro ⟨w, hw, hw1, hw2⟩
            exact ⟨w, List.mem_append_right _ (List.mem_cons_of_mem _ hw), hw1, hw2⟩
          · rintro ⟨w, hw, hw1, hw2⟩
            rcases List.mem_append.mp hw with hw | hw
            · exact (lt_asymm (hb_gt.trans hw1) (hle₂ w hw)).elim
            · rcases List.mem_cons.mp hw with rfl | hw
              · exact (lt_asymm hb_gt hw1).elim
              · exact ⟨w, hw, hw1, hw2⟩
        rw [h1, h2]
        exact hbet b c (List.mem_cons_of_mem _ hb) (List.mem_cons_of_mem _ hc) hbc
      · intro b hb
        have hb_gt : a.1 < b.1 := hgt₁ b (List.mem_filter.mp (hs₁'.symm ▸ hb)).1
        have h1 : (∃ w ∈ s₁, b.1 < w.1) ↔ ∃ w ∈ p₁ ++ a :: s₁, b.1 < w.1 := by
          constructor
          · rintro ⟨w, hw, hw1⟩
            exact ⟨w, List.mem_append_right _ (List.mem_cons_of_mem _ hw), hw1⟩
          · rintro ⟨w, hw, hw1⟩
            rcases List.mem_append.mp hw with hw | hw
            · exact (lt_asymm (hb_gt.trans hw1) (hle₁ w hw)).elim
            · rcases List.mem_cons.mp hw with rfl | hw
              · exact (lt_asymm hb_gt hw1).elim
              · exact ⟨w, hw, hw1⟩
        have h2 : (∃ w ∈ s₂, b.1 < w.1) ↔ ∃ w ∈ p₂ ++ a :: s₂, b.1 < w.1 := by
          constructor
          · rintro ⟨w, hw, hw1⟩
            exact ⟨w, List.mem_append_right _ (List.mem_cons_of_mem _ hw), hw1⟩
          · rintro ⟨w, hw, hw1⟩
            rcases List.mem_append.mp hw with hw | hw
            · exact (lt_asymm (hb_gt.trans hw1) (hle₂ w hw)).elim
            · rcases List.mem_cons.mp hw with rfl | hw
              · exact (lt_asymm hb_gt hw1).elim
              · exact ⟨w, hw, hw1⟩
        rw [h1, h2]
        exact hgt b (List.mem_cons_of_mem _ hb)
  apply htail (zs₁.filter fun z => (f₁ z).isSome) zs₁ zs₂ hs₁ hs₂ rfl hfilt.symm heq
  · intro _
    obtain ⟨z₁, hz₁, _⟩ := hhead₁
    obtain ⟨z₂, hz₂, _⟩ := hhead₂
    exact iff_of_true (List.ne_nil_of_mem hz₁) (List.ne_nil_of_mem hz₂)
  · intro a ks hks
    have ha₁ := List.mem_filter.mp (show a ∈ zs₁.filter (fun z => (f₁ z).isSome) by rw [hks]; simp)
    have ha₂ := List.mem_filter.mp (show a ∈ zs₂.filter (fun z => (f₂ z).isSome) by rw [← hfilt, hks]; simp)
    obtain ⟨z₁, hz₁, hlt₁⟩ := hhead₁
    obtain ⟨z₂, hz₂, hlt₂⟩ := hhead₂
    exact iff_of_true
      ⟨z₁, hz₁, hlt₁ a ha₁.1 (Option.isSome_iff_ne_none.mp ha₁.2)⟩
      ⟨z₂, hz₂, hlt₂ a ha₂.1 (Option.isSome_iff_ne_none.mp ha₂.2)⟩
  · exact hmid
  · intro a ha
    have ha₁ := List.mem_filter.mp ha
    have ha₂ := List.mem_filter.mp (hfilt ▸ ha)
    obtain ⟨z₁, hz₁, hlt₁⟩ := hlast₁
    obtain ⟨z₂, hz₂, hlt₂⟩ := hlast₂
    exact iff_of_true
      ⟨z₁, hz₁, hlt₁ a ha₁.1 (Option.isSome_iff_ne_none.mp ha₁.2)⟩
      ⟨z₂, hz₂, hlt₂ a ha₂.1 (Option.isSome_iff_ne_none.mp ha₂.2)⟩

private lemma spans_sorted (g t : ℕ) (U : Finset ℕ) :
    (D2.spans g t U).Pairwise fun a b => a.1 < b.1 := by
  unfold D2.spans
  rw [List.pairwise_map]
  exact (D2.runStarts _).sortedLT_sort.pairwise

private lemma filter_eq_of_sorted {xs ys : List D2.Span}
    (hx : xs.Pairwise fun a b => a.1 < b.1) (hy : ys.Pairwise fun a b => a.1 < b.1)
    (he : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases ((he y).mpr List.mem_cons_self)
  | cons x xs ih =>
    cases ys with
    | nil => cases ((he x).mp List.mem_cons_self)
    | cons y ys =>
      have hx' := List.pairwise_cons.mp hx
      have hy' := List.pairwise_cons.mp hy
      have hxy : x = y := by
        rcases List.mem_cons.mp ((he x).mp List.mem_cons_self) with rfl | hxm
        · rfl
        · rcases List.mem_cons.mp ((he y).mpr List.mem_cons_self) with rfl | hym
          · rfl
          · exact (lt_asymm (hx'.1 y hym) (hy'.1 x hxm)).elim
      subst hxy
      congr 1
      apply ih hx'.2 hy'.2
      intro z
      constructor
      · intro hz
        rcases List.mem_cons.mp ((he z).mp (List.mem_cons_of_mem _ hz)) with rfl | hz'
        · exact (lt_irrefl _ (hx'.1 z hz)).elim
        · exact hz'
      · intro hz
        rcases List.mem_cons.mp ((he z).mpr (List.mem_cons_of_mem _ hz)) with rfl | hz'
        · exact (lt_irrefl _ (hy'.1 z hz)).elim
        · exact hz'

theorem tracks_initial {g R : ℕ} {P : Finset ℕ} {s : Source d t}
    {bs : List (D4.Block d)} {b : D4.Block d}
    (hs : s ∈ sources d t) (hg : 1 ≤ g) (hP : ∀ i ∈ P, i ≤ t)
    (hsep : (bs.map D4.Block.span).Pairwise (P4.Apart g)) (hb : b ∈ bs)
    (hc : P7.Shuffle.Covers bs (D2.beginReplay g R P s)) :
    let c := D2.beginReplay g R P s
    Tracks b c.work
      (D2.beginReplay g R (D4.blockers (D4.restrictTo g R c b))
        (D4.restrictSource s b.span)).work := by
  intro c
  let S := insert 0 (insert t P)
  let S' := insert 0 (insert t (S.filter fun i => D4.inside b.span i))
  let U := D2.support R s ∪ S
  let U' := D2.support R (D4.restrictSource s b.span) ∪ S'
  have hbl : insert 0 (insert t (D4.blockers (D4.restrictTo g R c b))) = S' := by
    rw [P7.blockers_restrict, P7.blockers_start]
  have hcov := covers_support hs hg hP hc
  have hsup := support_restrict hs hg hsep hcov (List.mem_map_of_mem hb)
  have hS : ∀ j ∈ S, j ≤ t := by
    intro j hj; simp only [S, mem_insert] at hj
    rcases hj with rfl | rfl | hj
    · exact Nat.zero_le _
    · exact le_rfl
    · exact hP j hj
  have hS'_sub : S' ⊆ S := by
    intro j hj; simp only [S', mem_insert, mem_filter] at hj
    rcases hj with rfl | rfl | ⟨hj, _⟩
    · simp [S]
    · simp [S]
    · exact hj
  have hU_b : ∀ j ∈ U, j ≤ t := fun j hj =>
    (mem_union.mp hj).elim (P3.support_bound hs j) (hS j)
  have hU'_b : ∀ j ∈ U', j ≤ t := fun j hj =>
    (mem_union.mp hj).elim (fun h => P3.support_bound hs j (by rw [hsup] at h; exact (mem_filter.mp h).1))
      (fun h => hS j (hS'_sub h))
  let f₁ : D2.Span → Option (WWord d) := fun z => visible b (D2.item R s S z)
  let f₂ : D2.Span → Option (WWord d) := fun z => face (D2.item R (D4.restrictSource s b.span) S' z)
  have hw₁ : c.work.map (visible b) = (D2.spans g t U).map f₁ := by
    change ((D2.spans g t U).map (D2.item R s S)).map (visible b) = _
    rw [List.map_map]; rfl
  have hw₂ : (D2.beginReplay g R (D4.blockers (D4.restrictTo g R c b))
      (D4.restrictSource s b.span)).work.map face = (D2.spans g t U').map f₂ := by
    change ((D2.spans g t (D2.support R (D4.restrictSource s b.span) ∪
      insert 0 (insert t (D4.blockers (D4.restrictTo g R c b))))).map
      (D2.item R (D4.restrictSource s b.span)
        (insert 0 (insert t (D4.blockers (D4.restrictTo g R c b)))))).map face = _
    rw [hbl, List.map_map]; rfl
  unfold Tracks
  rw [hw₁, hw₂]
  have hf₁_some (z : D2.Span) : (f₁ z).isSome = true ↔
      Disjoint S (Icc z.1 z.2) ∧ D4.inside b.span z.1 = true := by
    unfold f₁ D2.item
    split
    · rename_i hdisj
      simp only [visible, Item.lo, D2.freeWord, face, SC.Phi.N.lemmaB_inj_aux.jw]
      split <;> simp [*]
    · rename_i hdisj
      simp [visible, face, SC.Phi.N.lemmaB_inj_aux.jw, hdisj]
  have hf₂_some (z : D2.Span) : (f₂ z).isSome = true ↔ Disjoint S' (Icc z.1 z.2) := by
    unfold f₂ D2.item
    split <;> simp [face, SC.Phi.N.lemmaB_inj_aux.jw, *]
  have hfilt : (D2.spans g t U).filter (fun z => (f₁ z).isSome) =
      (D2.spans g t U').filter (fun z => (f₂ z).isSome) := by
    apply filter_eq_of_sorted
      ((spans_sorted g t U).sublist List.filter_sublist)
      ((spans_sorted g t U').sublist List.filter_sublist)
    intro z
    simp only [List.mem_filter, hf₁_some, hf₂_some]
    simpa only [and_assoc] using free_span_iff hs hg hP hsep hb hc z
  have hfree_sub : ∀ z ∈ (D2.spans g t U).filter (fun z => (f₁ z).isSome),
      P4.region z ⊆ P4.region b.span := by
    intro z hz
    obtain ⟨hzU, hz'⟩ := List.mem_filter.mp hz
    obtain ⟨hdisj, hin⟩ := (hf₁_some z).mp hz'
    have hdisj0 : Disjoint (insert 0 (insert t P)) (Icc z.1 z.2) := hdisj
    have hmem_wd : Item.wd (D2.freeWord R s z) ∈ c.work :=
      List.mem_map.mpr ⟨z, hzU, by simp only [D2.item, if_pos hdisj0]⟩
    have hord := (P3.mem_spans.mp hzU).ord
    have hh := P4.contains_of_cover hg hsep (List.mem_map_of_mem hb)
      (mem_Icc.mpr (of_decide_eq_true hin)) (mem_Icc.mpr ⟨le_rfl, hord⟩) (hc.free _ hmem_wd)
    exact Icc_subset_Icc hh.1 hh.2
  have heqf : ∀ z ∈ (D2.spans g t U).filter (fun z => (f₁ z).isSome), f₁ z = f₂ z := by
    intro z hz
    have hsub := hfree_sub z hz
    obtain ⟨hzU, hz'⟩ := List.mem_filter.mp hz
    obtain ⟨hdisj, hin⟩ := (hf₁_some z).mp hz'
    have hdisj' : Disjoint S' (Icc z.1 z.2) := hdisj.mono_left hS'_sub
    have hord := (P3.mem_spans.mp hzU).ord
    simp only [f₁, f₂, D2.item, if_pos hdisj, if_pos hdisj', visible, Item.lo, D2.freeWord,
      if_pos hin, face, SC.Phi.N.lemmaB_inj_aux.jw]
    exact congrArg some (freeWord_restrict hs hg hsep hcov (List.mem_map_of_mem hb) hsub hord).symm
  have hhead : ∀ (V B : Finset ℕ) (f : D2.Span → Option (WWord d)),
      0 ∈ B → B ⊆ V → (∀ j ∈ V, j ≤ t) →
      (∀ z, f z ≠ none → Disjoint B (Icc z.1 z.2)) →
      ∃ z ∈ D2.spans g t V, ∀ w ∈ D2.spans g t V, f w ≠ none → z.1 < w.1 := by
    intro V B f h0 hBV hVb hf
    obtain ⟨z, hz, h0z⟩ := P3.Cut.containing_span (hBV h0) (Nat.zero_le t) g
    have hz0 : z.1 = 0 := Nat.eq_zero_of_le_zero (mem_Icc.mp h0z).1
    refine ⟨z, hz, fun w hw hfw => ?_⟩
    have hw0 : 0 ∉ Icc w.1 w.2 := disjoint_left.mp (hf w hfw) h0
    have hwo := (P3.mem_spans.mp hw).ord
    rw [hz0]
    by_contra hle
    have : w.1 = 0 := by omega
    exact hw0 (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hlast : ∀ (V B : Finset ℕ) (f : D2.Span → Option (WWord d)),
      t ∈ B → B ⊆ V → (∀ j ∈ V, j ≤ t) →
      (∀ z, f z ≠ none → Disjoint B (Icc z.1 z.2)) →
      ∃ z ∈ D2.spans g t V, ∀ w ∈ D2.spans g t V, f w ≠ none → w.1 < z.1 := by
    intro V B f htB hBV hVb hf
    obtain ⟨z, hz, htz⟩ := P3.Cut.containing_span (hBV htB) le_rfl g
    refine ⟨z, hz, fun w hw hfw => ?_⟩
    have hwt : t ∉ Icc w.1 w.2 := disjoint_left.mp (hf w hfw) htB
    have hne : w ≠ z := fun h => hwt (h ▸ htz)
    have hsepV := P4.apart_spans g t V hVb
    have hord := (P3.mem_spans.mp hw).ord
    have hzle := (P3.mem_spans.mp hz).le
    have hwle := (P3.mem_spans.mp hw).le
    have hcmp : w.2 + g < z.1 ∨ z.2 + g < w.1 := by
      obtain ⟨i₁, rfl⟩ := List.mem_iff_get.mp hw
      obtain ⟨i₂, rfl⟩ := List.mem_iff_get.mp hz
      rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · exact Or.inl (hsepV.rel_get_of_lt hlt)
      · exact (hne (by rw [heq])).elim
      · exact Or.inr (hsepV.rel_get_of_lt hgt)
    rcases hcmp with h1 | h2
    · omega
    · have := (mem_Icc.mp htz).2; omega
  apply pack_eq_of_spans (spans_sorted g t U) (spans_sorted g t U') hfilt heqf
  · exact hhead U S f₁ (by simp [S]) subset_union_right hU_b
      (fun z h => ((hf₁_some z).mp (Option.isSome_iff_ne_none.mpr h)).1)
  · exact hhead U' S' f₂ (by simp [S']) subset_union_right hU'_b
      (fun z h => (hf₂_some z).mp (Option.isSome_iff_ne_none.mpr h))
  · exact hlast U S f₁ (by simp [S]) subset_union_right hU_b
      (fun z h => ((hf₁_some z).mp (Option.isSome_iff_ne_none.mpr h)).1)
  · exact hlast U' S' f₂ (by simp [S']) subset_union_right hU'_b
      (fun z h => (hf₂_some z).mp (Option.isSome_iff_ne_none.mpr h))
  · intro a c ha hc hac
    have ha_sub := hfree_sub a ha
    have hc_sub := hfree_sub c hc
    have haU : a ∈ D2.spans g t U := (List.mem_filter.mp ha).1
    have hcU : c ∈ D2.spans g t U := (List.mem_filter.mp hc).1
    have haU' : a ∈ D2.spans g t U' := (List.mem_filter.mp (hfilt ▸ ha)).1
    have hcU' : c ∈ D2.spans g t U' := (List.mem_filter.mp (hfilt ▸ hc)).1
    have hbetween_in : ∀ j, a.2 < j → j < c.1 → j ∈ P4.region b.span := by
      intro j h1 h2
      have ha1 := (mem_Icc.mp (ha_sub (mem_Icc.mpr ⟨le_rfl, (P3.mem_spans.mp haU).ord⟩))).1
      have ha2 := (P3.mem_spans.mp haU).ord
      have hc2 := (mem_Icc.mp (hc_sub (mem_Icc.mpr ⟨(P3.mem_spans.mp hcU).ord, le_rfl⟩))).2
      have hc1 := (P3.mem_spans.mp hcU).ord
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hUU' : ∀ j ∈ P4.region b.span, j ∈ U ↔ j ∈ U' := by
      intro j hj
      simp only [U, U', mem_union, hsup, mem_filter, hj, and_true]
      apply or_congr Iff.rfl
      simp only [S', mem_insert, mem_filter, D4.inside, decide_eq_true_eq]
      constructor
      · intro hjS
        exact Or.inr (Or.inr ⟨hjS, mem_Icc.mp hj⟩)
      · intro hjS'
        exact hS'_sub (by simpa [S', D4.inside] using hjS')
    have hchar : ∀ (V : Finset ℕ) (hVb : ∀ j ∈ V, j ≤ t),
        a ∈ D2.spans g t V → c ∈ D2.spans g t V →
        ((∃ w ∈ D2.spans g t V, a.1 < w.1 ∧ w.1 < c.1) ↔
         (∃ j ∈ V, a.2 < j ∧ j < c.1)) := by
      intro V hVb haV hcV
      have hsepV := P4.apart_spans g t V hVb
      have hord_a := (P3.mem_spans.mp haV).ord
      have hord_c := (P3.mem_spans.mp hcV).ord
      have ha_lt_c : a.2 + g < c.1 := by
        obtain ⟨i₁, rfl⟩ := List.mem_iff_get.mp haV
        obtain ⟨i₂, rfl⟩ := List.mem_iff_get.mp hcV
        rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
        · exact hsepV.rel_get_of_lt hlt
        · rw [heq] at hac; exact (lt_irrefl _ hac).elim
        · have hgt' : ((D2.spans g t V).get i₂).2 + g < ((D2.spans g t V).get i₁).1 :=
            hsepV.rel_get_of_lt hgt
          omega
      constructor
      · rintro ⟨w, hw, h1, h2⟩
        have haw : a.2 + g < w.1 := by
          obtain ⟨i₁, rfl⟩ := List.mem_iff_get.mp haV
          obtain ⟨i₂, rfl⟩ := List.mem_iff_get.mp hw
          rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
          · exact hsepV.rel_get_of_lt hlt
          · rw [heq] at h1; exact (lt_irrefl _ h1).elim
          · have hgt' : ((D2.spans g t V).get i₂).2 + g < ((D2.spans g t V).get i₁).1 :=
              hsepV.rel_get_of_lt hgt
            have hord_w := (P3.mem_spans.mp hw).ord
            omega
        exact ⟨w.1, ((P3.mem_spans.mp hw).ends hVb).1, by omega, h2⟩
      · rintro ⟨j, hjV, h1, h2⟩
        obtain ⟨w, hw, hjw⟩ := P3.Cut.containing_span hjV (hVb j hjV) g
        have hwne_a : w ≠ a := fun h => by rw [h, mem_Icc] at hjw; omega
        have hwne_c : w ≠ c := fun h => by rw [h, mem_Icc] at hjw; omega
        have haw : a.2 + g < w.1 := by
          obtain ⟨i₁, rfl⟩ := List.mem_iff_get.mp haV
          obtain ⟨i₂, rfl⟩ := List.mem_iff_get.mp hw
          rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
          · exact hsepV.rel_get_of_lt hlt
          · exact (hwne_a (by rw [heq])).elim
          · have hgt' : ((D2.spans g t V).get i₂).2 + g < ((D2.spans g t V).get i₁).1 :=
              hsepV.rel_get_of_lt hgt
            rw [mem_Icc] at hjw; omega
        have hwc : w.2 + g < c.1 := by
          obtain ⟨i₁, rfl⟩ := List.mem_iff_get.mp hw
          obtain ⟨i₂, rfl⟩ := List.mem_iff_get.mp hcV
          rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
          · exact hsepV.rel_get_of_lt hlt
          · exact (hwne_c (by rw [heq])).elim
          · have hgt' : ((D2.spans g t V).get i₂).2 + g < ((D2.spans g t V).get i₁).1 :=
              hsepV.rel_get_of_lt hgt
            rw [mem_Icc] at hjw; omega
        have hord_w := (P3.mem_spans.mp hw).ord
        exact ⟨w, hw, by omega, by omega⟩
    rw [hchar U hU_b haU hcU, hchar U' hU'_b haU' hcU']
    constructor
    · rintro ⟨j, hj, h1, h2⟩
      exact ⟨j, (hUU' j (hbetween_in j h1 h2)).mp hj, h1, h2⟩
    · rintro ⟨j, hj, h1, h2⟩
      exact ⟨j, (hUU' j (hbetween_in j h1 h2)).mpr hj, h1, h2⟩

end CritFPTAS.CA1V2J.P21.altAgy
end
