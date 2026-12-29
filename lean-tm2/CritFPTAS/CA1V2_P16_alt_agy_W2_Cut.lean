import CritFPTAS.CA1V2_P16_alt_agy_W2Split
import CritFPTAS.CA1V2_P16_alt_agy_DartHardCore
import CritFPTAS.CA1V2_P16_core

/-!
# CA-1 v2, P16 (`altAgy`). `(W2)` Exact `DartHardCore` Gas and Required-Sum Cut

Builds on `W2Split.placed_split_equiv` and `DartHardCore` to deliver:

1. **Deterministic site-reachability and connected components** (`cutReachSites`,
   `CutConnected`, `CutPureReq`) on `Fin (x.t + 1)`.
2. **Exact `DartHardCore.mkDartGas` representation of `Fibre.optional`**
   (`cut_optional_avoid_eq_dartPartSum`, `cut_optional_eq_mkDartGas`, `cut_optional_exponent_le`):
   proves by strong induction on `S.card` that `Fibre.optional S = (cutOptGas ...).Z S`
   identically, yielding the `Connected.exponent` upper bound via `DartHardCore.mkDartGas_exponent_le`.
3. **Exact `DartHardCoreForm` factorization of `Fibre.restrict D k`**
   (`cut_restrict_dartHardCore`, `cut_cost_restrict_le_placedReq`):
   splits every placement in `Fibre.restrict D k S` along its required-component closure
   `cutReqClosure` into `(r : CutPlacedReq, z_opt)`, giving an exact `DartHardCoreForm`
   and bounding `Connected.cost (Fibre.optional) (Fibre.restrict D k) δ` over `CutPlacedReq(D, k)`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P16
open P21.Path P21.Slice P21.Transport P21.Occurrence
open CritFPTAS.CA1V2J.P16.altAgy.W2

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## 1. Site-reachability closure and connected components -/

section ReachClosure
variable {d m : ℕ}

/-- One step of site-reachability expansion along overlapping `Fibre.sites` in `c`. -/
def cutReachStep {t : ℕ} (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1))) :
    Finset (Fin (t + 1)) :=
  S ∪ (c.filter fun I => !decide (Disjoint (Fibre.sites L I) S)).foldr
    (fun I acc => Fibre.sites L I ∪ acc) ∅

/-- Finite site-reachability closure of `S` in `c` (`t + 1` steps saturate on `Fin (t + 1)`). -/
def cutReachSites {t : ℕ} (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1))) :
    Finset (Fin (t + 1)) :=
  (cutReachStep L c)^[t + 1] S

lemma subset_cutReachStep {t : ℕ} (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1))) :
    S ⊆ cutReachStep L c S := subset_union_left

private lemma mem_foldr_union_iff' {α β : Type*} [DecidableEq β]
    (f : α → Finset β) (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons a l ih => simp [mem_union, ih]

lemma mem_cutReachStep_iff {t : ℕ} (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1)))
    (s : Fin (t + 1)) :
    s ∈ cutReachStep L c S ↔
      s ∈ S ∨ ∃ I ∈ c, ¬ Disjoint (Fibre.sites L I) S ∧ s ∈ Fibre.sites L I := by
  unfold cutReachStep
  rw [mem_union, mem_foldr_union_iff']
  simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  tauto

lemma cutReachStep_mono {t : ℕ} (L : Plan d) (c : List (Part d t)) {S₁ S₂ : Finset (Fin (t + 1))}
    (h : S₁ ⊆ S₂) : cutReachStep L c S₁ ⊆ cutReachStep L c S₂ := by
  intro s hs
  rw [mem_cutReachStep_iff] at hs ⊢
  rcases hs with hs | ⟨I, hI, hnd, hsI⟩
  · exact Or.inl (h hs)
  · exact Or.inr ⟨I, hI, fun hdj => hnd (hdj.mono_right h), hsI⟩

lemma cutReachStep_subset_of_list {t : ℕ} (L : Plan d) {c₁ c₂ : List (Part d t)}
    (hsub : ∀ I ∈ c₁, I ∈ c₂) (S : Finset (Fin (t + 1))) :
    cutReachStep L c₁ S ⊆ cutReachStep L c₂ S := by
  intro s hs
  rw [mem_cutReachStep_iff] at hs ⊢
  rcases hs with hs | ⟨I, hI, hnd, hsI⟩
  · exact Or.inl hs
  · exact Or.inr ⟨I, hsub I hI, hnd, hsI⟩

lemma subset_cutReachStep_iter {t : ℕ} (L : Plan d) (c : List (Part d t))
    (S : Finset (Fin (t + 1))) : ∀ n : ℕ, S ⊆ (cutReachStep L c)^[n] S
  | 0 => Subset.rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (subset_cutReachStep_iter L c S n).trans (subset_cutReachStep L c _)

lemma subset_cutReachSites {t : ℕ} (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1))) :
    S ⊆ cutReachSites L c S := subset_cutReachStep_iter L c S (t + 1)

lemma cutReachStep_iter_mono_set {t : ℕ} (L : Plan d) (c : List (Part d t))
    {S₁ S₂ : Finset (Fin (t + 1))} (h : S₁ ⊆ S₂) :
    ∀ n : ℕ, (cutReachStep L c)^[n] S₁ ⊆ (cutReachStep L c)^[n] S₂
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact cutReachStep_mono L c (cutReachStep_iter_mono_set L c h n)

lemma cutReachSites_mono_set {t : ℕ} (L : Plan d) (c : List (Part d t))
    {S₁ S₂ : Finset (Fin (t + 1))} (h : S₁ ⊆ S₂) :
    cutReachSites L c S₁ ⊆ cutReachSites L c S₂ :=
  cutReachStep_iter_mono_set L c h (t + 1)

lemma cutReachStep_iter_mono_list {t : ℕ} (L : Plan d) {c₁ c₂ : List (Part d t)}
    (hsub : ∀ I ∈ c₁, I ∈ c₂) (S : Finset (Fin (t + 1))) :
    ∀ n : ℕ, (cutReachStep L c₁)^[n] S ⊆ (cutReachStep L c₂)^[n] S
  | 0 => Subset.rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (cutReachStep_mono L c₁ (cutReachStep_iter_mono_list L hsub S n)).trans
      (cutReachStep_subset_of_list L hsub _)

lemma cutReachSites_mono_list {t : ℕ} (L : Plan d) {c₁ c₂ : List (Part d t)}
    (hsub : ∀ I ∈ c₁, I ∈ c₂) (S : Finset (Fin (t + 1))) :
    cutReachSites L c₁ S ⊆ cutReachSites L c₂ S :=
  cutReachStep_iter_mono_list L hsub S (t + 1)

lemma cutReachSites_idem {t : ℕ} (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1))) :
    cutReachStep L c (cutReachSites L c S) = cutReachSites L c S := by
  let f := cutReachStep L c
  have hmono : ∀ n, f^[n] S ⊆ f^[n + 1] S := fun n => by
    rw [Function.iterate_succ_apply']; exact subset_cutReachStep L c _
  have hfix : ∀ k, f^[k] S = f^[k + 1] S → ∀ m, k ≤ m → f^[m] S = f^[k] S := by
    intro k hk m hkm
    induction m with
    | zero => cases Nat.le_zero.mp hkm; rfl
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
      · rfl
      · rw [Function.iterate_succ_apply', ih (Nat.lt_succ_iff.mp hlt),
          ← Function.iterate_succ_apply' f k S, ← hk]
  by_contra hne
  have hstrict : ∀ k ≤ t + 1, (f^[k] S).card < (f^[k + 1] S).card := by
    intro k hk
    have hneq : f^[k] S ≠ f^[k + 1] S := fun heq => by
      have h1 := hfix k heq (t + 1) hk
      have h2 := hfix k heq (t + 2) (by omega)
      apply hne
      unfold cutReachSites
      change f (f^[t + 1] S) = f^[t + 1] S
      rw [← Function.iterate_succ_apply' f (t + 1) S, h2, h1]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono k, hneq⟩)
  have hge : ∀ k ≤ t + 2, k ≤ (f^[k] S).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := hstrict k (by omega)
      have := ih (by omega)
      omega
  have hcard := hge (t + 2) le_rfl
  have hmax : (f^[t + 2] S).card ≤ t + 1 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (f^[t + 2] S)
  omega

lemma cutReachSites_splits {t : ℕ} (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1)))
    {I : Part d t} (hI : I ∈ c) :
    Fibre.sites L I ⊆ cutReachSites L c S ∨ Disjoint (Fibre.sites L I) (cutReachSites L c S) := by
  by_cases hdj : Disjoint (Fibre.sites L I) (cutReachSites L c S)
  · exact Or.inr hdj
  · left
    intro s hs
    rw [← cutReachSites_idem L c S, mem_cutReachStep_iff]
    exact Or.inr ⟨I, hI, hdj, hs⟩

lemma cutReachStep_iter_subset_of_closed {t : ℕ} (L : Plan d) (c : List (Part d t))
    {S T : Finset (Fin (t + 1))} (hST : S ⊆ T)
    (hcl : ∀ I ∈ c, ¬ Disjoint (Fibre.sites L I) T → Fibre.sites L I ⊆ T) :
    ∀ n : ℕ, (cutReachStep L c)^[n] S ⊆ T
  | 0 => hST
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := cutReachStep_iter_subset_of_closed L c hST hcl n
    intro s hs
    rw [mem_cutReachStep_iff] at hs
    rcases hs with hs | ⟨I, hI, hnd, hsI⟩
    · exact ih hs
    · exact hcl I hI (fun hdj => hnd (hdj.mono_right ih)) hsI

lemma cutReachSites_subset_of_closed {t : ℕ} (L : Plan d) (c : List (Part d t))
    {S T : Finset (Fin (t + 1))} (hST : S ⊆ T)
    (hcl : ∀ I ∈ c, ¬ Disjoint (Fibre.sites L I) T → Fibre.sites L I ⊆ T) :
    cutReachSites L c S ⊆ T :=
  cutReachStep_iter_subset_of_closed L c hST hcl (t + 1)

lemma cutReachSites_of_forall2_sites {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (altAgy.PartEquiv L p x w) c₁ c₂)
    (S : Finset (Fin (x.t + 1))) :
    cutReachSites L c₁ S = cutReachSites L c₂ S := by
  have hstep : ∀ U, cutReachStep L c₁ U = cutReachStep L c₂ U := by
    intro U
    ext s
    rw [mem_cutReachStep_iff, mem_cutReachStep_iff]
    refine or_congr Iff.rfl ⟨fun ⟨I, hI, hnd, hsI⟩ => ?_, fun ⟨J, hJ, hnd, hsJ⟩ => ?_⟩
    · obtain ⟨J, hJ, hIJ⟩ := forall2_mem_left h hI
      have hs : Fibre.sites L I = Fibre.sites L J := by simp [Fibre.sites, hIJ.recd]
      exact ⟨J, hJ, hs ▸ hnd, hs ▸ hsI⟩
    · obtain ⟨I, hI, hIJ⟩ := forall2_mem_right h hJ
      have hs : Fibre.sites L I = Fibre.sites L J := by simp [Fibre.sites, hIJ.recd]
      exact ⟨I, hI, hs.symm ▸ hnd, hs.symm ▸ hsJ⟩
  have hiter : ∀ n : ℕ, (cutReachStep L c₁)^[n] S = (cutReachStep L c₂)^[n] S := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]
  exact hiter (x.t + 1)

/-- A placement `c` is `Fibre.sites`-connected if it is nonempty and admits no nontrivial
`Fibre.footprint`-disjoint bipartition. -/
def CutConnected {t : ℕ} (L : Plan d) (c : List (Part d t)) : Prop :=
  c ≠ [] ∧ ∀ Q : Part d t → Bool,
    Disjoint (Fibre.footprint L (c.filter Q)) (Fibre.footprint L (c.filter fun I => !Q I)) →
    c.filter Q = [] ∨ c.filter (fun I => !Q I) = []

lemma cutConnected_of_forall2_sites {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (altAgy.PartEquiv L p x w) c₁ c₂) :
    CutConnected L c₁ ↔ CutConnected L c₂ := by
  have haux : ∀ {a b : List (Part d x.t)}, List.Forall₂ (altAgy.PartEquiv L p x w) a b →
      CutConnected L a → CutConnected L b := by
    intro a b hab ⟨hne, hconn⟩
    refine ⟨fun hb => hne (List.forall₂_nil_right_iff.mp (hb ▸ hab)), fun Q hdj => ?_⟩
    classical
    let S₁ := Fibre.footprint L (b.filter Q)
    let Q' : Part d x.t → Bool := fun I => decide (Fibre.sites L I ⊆ S₁)
    have hflt_eq : ∀ I ∈ b, Q' I = Q I := by
      intro I hI
      cases hQI : Q I with
      | true =>
        refine decide_eq_true (fun s hs => (mem_footprint_iff L _ s).mpr
          ⟨I, List.mem_filter.mpr ⟨hI, hQI⟩, hs⟩)
      | false =>
        refine decide_eq_false fun hsub => ?_
        obtain ⟨s, hs⟩ := sites_nonempty L I
        exact disjoint_left.mp hdj (hsub hs)
          ((mem_footprint_iff L _ s).mpr ⟨I, List.mem_filter.mpr ⟨hI, by simp [hQI]⟩, hs⟩)
    have hfb1 : b.filter Q = b.filter Q' := List.filter_congr fun I hI => (hflt_eq I hI).symm
    have hfb2 : b.filter (fun I => !Q I) = b.filter (fun I => !Q' I) :=
      List.filter_congr fun I hI => congrArg (!·) (hflt_eq I hI).symm
    have hfa_flt : ∀ (P : Part d x.t → Bool),
        (∀ I J, altAgy.PartEquiv L p x w I J → P I = P J) →
        List.Forall₂ (altAgy.PartEquiv L p x w) (a.filter P) (b.filter P) := by
      intro P hP
      clear hdj hfb1 hfb2 hflt_eq hconn hne S₁ Q'
      induction hab with
      | nil => exact .nil
      | @cons I J _ _ hIJ _ ih =>
        simp only [List.filter_cons, hP I J hIJ]
        split_ifs
        · exact .cons hIJ ih
        · exact ih
    have hfa1 := hfa_flt Q' fun I J hIJ => by
      have hs : Fibre.sites L I = Fibre.sites L J := by simp only [Fibre.sites, hIJ.recd]
      simp only [Q', hs]
    have hfa2 := hfa_flt (fun I => !Q' I) fun I J hIJ => by
      have hs : Fibre.sites L I = Fibre.sites L J := by simp only [Fibre.sites, hIJ.recd]
      simp only [Q', hs]
    have hdj_a : Disjoint (Fibre.footprint L (a.filter Q'))
        (Fibre.footprint L (a.filter fun I => !Q' I)) := by
      rw [footprint_of_forall2_sites hfa1, footprint_of_forall2_sites hfa2, ← hfb1, ← hfb2]
      exact hdj
    rcases hconn Q' hdj_a with h1 | h2
    · left; rw [hfb1]; exact List.forall₂_nil_left_iff.mp (h1 ▸ hfa1)
    · right; rw [hfb2]; exact List.forall₂_nil_left_iff.mp (h2 ▸ hfa2)
  exact ⟨haux h, haux (forall2_symm h fun _ _ hIJ => hIJ.symm)⟩

lemma cutReachSites_component_connected {t : ℕ} (L : Plan d) (c : List (Part d t))
    (i₀ : Fin (t + 1)) (hi₀ : i₀ ∈ Fibre.footprint L c) :
    let T := cutReachSites L c {i₀}
    let Q_T : Part d t → Bool := fun I => decide (Fibre.sites L I ⊆ T)
    Fibre.footprint L (c.filter Q_T) = T ∧ CutConnected L (c.filter Q_T) := by
  dsimp only
  set T := cutReachSites L c {i₀}
  set Q_T : Part d t → Bool := fun I => decide (Fibre.sites L I ⊆ T)
  have hsub_T : Fibre.footprint L (c.filter Q_T) ⊆ T := by
    rw [footprint_subset_iff]
    intro I hI
    exact of_decide_eq_true (List.mem_filter.mp hI).2
  have hT_sub : T ⊆ Fibre.footprint L (c.filter Q_T) := by
    refine cutReachSites_subset_of_closed L c ?_ ?_
    · intro s hs
      rw [mem_singleton.mp hs]
      obtain ⟨I, hI, hiI⟩ := (mem_footprint_iff L c i₀).mp hi₀
      have hIT : Fibre.sites L I ⊆ T := by
        rcases cutReachSites_splits L c {i₀} hI with h | hdj
        · exact h
        · exfalso
          exact disjoint_left.mp hdj hiI (subset_cutReachSites L c {i₀} (mem_singleton_self i₀))
      exact (mem_footprint_iff L _ i₀).mpr ⟨I, List.mem_filter.mpr ⟨hI, decide_eq_true hIT⟩, hiI⟩
    · intro I hI hnd
      have hIT : Fibre.sites L I ⊆ T := by
        rcases cutReachSites_splits L c {i₀} hI with h | hdj
        · exact h
        · exact (hnd (hdj.mono_right hsub_T)).elim
      intro s hs
      exact (mem_footprint_iff L _ s).mpr ⟨I, List.mem_filter.mpr ⟨hI, decide_eq_true hIT⟩, hs⟩
  have hfoot_eq : Fibre.footprint L (c.filter Q_T) = T := Subset.antisymm hsub_T hT_sub
  refine ⟨hfoot_eq, ?_, ?_⟩
  · intro hnil
    have h0 : i₀ ∈ T := subset_cutReachSites L c {i₀} (mem_singleton_self i₀)
    rw [← hfoot_eq, hnil, footprint_nil] at h0
    exact notMem_empty i₀ h0
  · intro P hdj
    by_cases hi1 : i₀ ∈ Fibre.footprint L ((c.filter Q_T).filter P)
    · right
      have hT_sub1 : T ⊆ Fibre.footprint L ((c.filter Q_T).filter P) := by
        refine cutReachSites_subset_of_closed L c (singleton_subset_iff.mpr hi1) fun I hI hnd => ?_
        have hI1 : I ∈ c.filter Q_T := by
          refine List.mem_filter.mpr ⟨hI, decide_eq_true ?_⟩
          rcases cutReachSites_splits L c {i₀} hI with h | hdjT
          · exact h
          · exfalso
            have hsubP : Fibre.footprint L ((c.filter Q_T).filter P) ⊆ T := by
              rw [← hfoot_eq, footprint_subset_iff]
              intro J hJ s hs
              exact (mem_footprint_iff L _ s).mpr ⟨J, (List.mem_filter.mp hJ).1, hs⟩
            exact hnd (hdjT.mono_right hsubP)
        cases hPI : P I with
        | true =>
          intro s hs
          exact (mem_footprint_iff L _ s).mpr ⟨I, List.mem_filter.mpr ⟨hI1, hPI⟩, hs⟩
        | false =>
          exfalso
          apply hnd
          refine disjoint_left.mpr fun s hsI hsP => disjoint_right.mp hdj ?_ hsP
          exact (mem_footprint_iff L _ s).mpr ⟨I, List.mem_filter.mpr ⟨hI1, by simp [hPI]⟩, hsI⟩
      apply List.filter_eq_nil_iff.mpr
      intro I hI
      by_contra hP
      have hPF : (!P I) = true := by simpa using hP
      obtain ⟨s, hs⟩ := sites_nonempty L I
      have hs1 : s ∈ Fibre.footprint L ((c.filter Q_T).filter P) :=
        hT_sub1 (of_decide_eq_true (List.mem_filter.mp hI).2 hs)
      have hs2 : s ∈ Fibre.footprint L ((c.filter Q_T).filter fun J => !P J) :=
        (mem_footprint_iff L _ s).mpr ⟨I, List.mem_filter.mpr ⟨hI, hPF⟩, hs⟩
      exact disjoint_left.mp hdj hs1 hs2
    · left
      have hi2 : i₀ ∈ Fibre.footprint L ((c.filter Q_T).filter fun J => !P J) := by
        have hiT : i₀ ∈ Fibre.footprint L (c.filter Q_T) :=
          hfoot_eq ▸ subset_cutReachSites L c {i₀} (mem_singleton_self i₀)
        obtain ⟨I, hI, hiI⟩ := (mem_footprint_iff L _ i₀).mp hiT
        cases hPI : P I with
        | true =>
          exact (hi1 ((mem_footprint_iff L _ i₀).mpr ⟨I, List.mem_filter.mpr ⟨hI, hPI⟩, hiI⟩)).elim
        | false =>
          exact (mem_footprint_iff L _ i₀).mpr ⟨I, List.mem_filter.mpr ⟨hI, by simp [hPI]⟩, hiI⟩
      have hT_sub2 : T ⊆ Fibre.footprint L ((c.filter Q_T).filter fun J => !P J) := by
        refine cutReachSites_subset_of_closed L c (singleton_subset_iff.mpr hi2) fun I hI hnd => ?_
        have hI1 : I ∈ c.filter Q_T := by
          refine List.mem_filter.mpr ⟨hI, decide_eq_true ?_⟩
          rcases cutReachSites_splits L c {i₀} hI with h | hdjT
          · exact h
          · exfalso
            have hsubP : Fibre.footprint L ((c.filter Q_T).filter fun J => !P J) ⊆ T := by
              rw [← hfoot_eq, footprint_subset_iff]
              intro J hJ s hs
              exact (mem_footprint_iff L _ s).mpr ⟨J, (List.mem_filter.mp hJ).1, hs⟩
            exact hnd (hdjT.mono_right hsubP)
        cases hPI : P I with
        | false =>
          intro s hs
          exact (mem_footprint_iff L _ s).mpr ⟨I, List.mem_filter.mpr ⟨hI1, by simp [hPI]⟩, hs⟩
        | true =>
          exfalso
          apply hnd
          refine disjoint_left.mpr fun s hsI hsP => disjoint_left.mp hdj ?_ hsP
          exact (mem_footprint_iff L _ s).mpr ⟨I, List.mem_filter.mpr ⟨hI1, hPI⟩, hsI⟩
      apply List.filter_eq_nil_iff.mpr
      intro I hI
      by_contra hP
      have hPT : P I = true := by simpa using hP
      obtain ⟨s, hs⟩ := sites_nonempty L I
      have hs2 : s ∈ Fibre.footprint L ((c.filter Q_T).filter fun J => !P J) :=
        hT_sub2 (of_decide_eq_true (List.mem_filter.mp hI).2 hs)
      have hs1 : s ∈ Fibre.footprint L ((c.filter Q_T).filter P) :=
        (mem_footprint_iff L _ s).mpr ⟨I, List.mem_filter.mpr ⟨hI, hPT⟩, hs⟩
      exact disjoint_left.mp hdj hs1 hs2

lemma cutReachSites_eq_of_connected_split {t : ℕ} (L : Plan d) (c : List (Part d t))
    (T : Finset (Fin (t + 1))) (i₀ : Fin (t + 1)) (hi₀ : i₀ ∈ T)
    (hfoot1 : Fibre.footprint L (c.filter fun I => decide (Fibre.sites L I ⊆ T)) = T)
    (hconn1 : CutConnected L (c.filter fun I => decide (Fibre.sites L I ⊆ T)))
    (hdj : Disjoint T (Fibre.footprint L (c.filter fun I => !decide (Fibre.sites L I ⊆ T)))) :
    cutReachSites L c {i₀} = T := by
  let Q_T : Part d t → Bool := fun I => decide (Fibre.sites L I ⊆ T)
  have hsub : cutReachSites L c {i₀} ⊆ T := by
    refine cutReachSites_subset_of_closed L c (singleton_subset_iff.mpr hi₀) fun I hI hnd => ?_
    by_cases hIT : Fibre.sites L I ⊆ T
    · exact hIT
    · exfalso
      have hI2 : I ∈ c.filter (fun J => !Q_T J) :=
        List.mem_filter.mpr ⟨hI, by simp [Q_T, hIT]⟩
      apply hnd
      refine disjoint_left.mpr fun s hsI hsT => disjoint_left.mp hdj hsT ?_
      exact (mem_footprint_iff L _ s).mpr ⟨I, hI2, hsI⟩
  refine Subset.antisymm hsub ?_
  set Sstar := cutReachSites L c {i₀}
  let P_S : Part d t → Bool := fun I => decide (Fibre.sites L I ⊆ Sstar)
  have hdj_P : Disjoint (Fibre.footprint L ((c.filter Q_T).filter P_S))
      (Fibre.footprint L ((c.filter Q_T).filter fun I => !P_S I)) := by
    refine disjoint_left.mpr fun s hs1 hs2 => ?_
    obtain ⟨I₁, hI₁, hsI₁⟩ := (mem_footprint_iff L _ s).mp hs1
    obtain ⟨I₂, hI₂, hsI₂⟩ := (mem_footprint_iff L _ s).mp hs2
    have h1 : Fibre.sites L I₁ ⊆ Sstar := of_decide_eq_true (List.mem_filter.mp hI₁).2
    have h2 : ¬ Fibre.sites L I₂ ⊆ Sstar := by
      have := (List.mem_filter.mp hI₂).2
      simpa [P_S] using this
    rcases cutReachSites_splits L c {i₀} (List.mem_filter.mp (List.mem_filter.mp hI₂).1).1 with h | hdjS
    · exact h2 h
    · exact disjoint_left.mp hdjS hsI₂ (h1 hsI₁)
  have h1_ne : (c.filter Q_T).filter P_S ≠ [] := by
    have hi1 : i₀ ∈ Fibre.footprint L (c.filter Q_T) := hfoot1 ▸ hi₀
    obtain ⟨I, hI, hiI⟩ := (mem_footprint_iff L _ i₀).mp hi1
    have hIS : Fibre.sites L I ⊆ Sstar := by
      rcases cutReachSites_splits L c {i₀} (List.mem_filter.mp hI).1 with h | hdjS
      · exact h
      · exact (disjoint_left.mp hdjS hiI (subset_cutReachSites L c {i₀} (mem_singleton_self i₀))).elim
    intro hnil
    have hm : I ∈ (c.filter Q_T).filter P_S := List.mem_filter.mpr ⟨hI, decide_eq_true hIS⟩
    rw [hnil] at hm; cases hm
  have h2_nil : (c.filter Q_T).filter (fun I => !P_S I) = [] :=
    (hconn1.2 P_S hdj_P).resolve_left h1_ne
  rw [← hfoot1, footprint_subset_iff]
  intro I hI
  by_contra hnot
  have hm : I ∈ (c.filter Q_T).filter (fun J => !P_S J) :=
    List.mem_filter.mpr ⟨hI, by simp [P_S, hnot]⟩
  rw [h2_nil] at hm; cases hm

end ReachClosure

/-! ## 2. Exact `mkDartGas` representation of `Fibre.optional` -/

section OptionalGas
variable {d m : ℕ}

lemma cut_dartPartSum_union_eq_filter {ι D Ω : Type} [DecidableEq ι] [DecidableEq D] [DecidableEq Ω]
    (s : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D) (w : Ω → ℂ)
    (B B' : Finset D) (U : Finset ι) :
    DartHardCore.dartPartSum s F Q w (B ∪ B') U =
      DartHardCore.dartPartSum (s.filter fun γ => Disjoint (Q γ) B) F Q w B' U := by
  classical
  unfold DartHardCore.dartPartSum
  refine sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [mem_filter, mem_powerset, DartHardCore.DartAdm, disjoint_union_right]
  constructor
  · rintro ⟨hAs, hU, hpw⟩
    exact ⟨fun γ hγ => mem_filter.mpr ⟨hAs hγ, (hU γ hγ).2.1⟩,
      ⟨fun γ hγ => ⟨(hU γ hγ).1, (hU γ hγ).2.2⟩, hpw⟩⟩
  · rintro ⟨hAs, hU, hpw⟩
    exact ⟨fun γ hγ => (mem_filter.mp (hAs hγ)).1,
      ⟨fun γ hγ => ⟨(hU γ hγ).1, (mem_filter.mp (hAs hγ)).2, (hU γ hγ).2⟩, hpw⟩⟩

lemma cut_dartPartSum_erase_site_avoid {ι D Ω : Type} [DecidableEq ι] [DecidableEq D] [DecidableEq Ω]
    (s : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D) (w : Ω → ℂ)
    (B : Finset D) (i : ι) (S : Finset ι) :
    DartHardCore.dartPartSum s F Q w B S - DartHardCore.dartPartSum s F Q w B (S.erase i) =
      ∑ γ ∈ s.filter (fun γ => i ∈ F γ ∧ F γ ⊆ S ∧ Disjoint (Q γ) B),
        w γ * DartHardCore.dartPartSum s F Q w (B ∪ Q γ) (S \ F γ) := by
  let sB := s.filter fun γ => Disjoint (Q γ) B
  have h1 : DartHardCore.dartPartSum s F Q w B S = DartHardCore.dartPartSum sB F Q w ∅ S := by
    simpa only [union_empty] using cut_dartPartSum_union_eq_filter s F Q w B ∅ S
  have h2 : DartHardCore.dartPartSum s F Q w B (S.erase i) =
      DartHardCore.dartPartSum sB F Q w ∅ (S.erase i) := by
    simpa only [union_empty] using cut_dartPartSum_union_eq_filter s F Q w B ∅ (S.erase i)
  rw [h1, h2, DartHardCore.dartPartSum_erase_site sB F Q w i S]
  refine sum_congr ?_ fun γ _ => ?_
  · ext γ; simp only [sB, mem_filter]; tauto
  · rw [cut_dartPartSum_union_eq_filter]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z_v v : ℂ) (θ : Fin x.t → Fin m)

local notation "L₀" => (plan hd Q ε h)

/-- Single `Fibre.sites`-connected optional placed configurations. -/
abbrev CutOptComp :=
  { z : Placed hd Q ε h p x w // isOpt L₀ p x z.1.2 ∧ CutConnected L₀ z.1.2 }

noncomputable instance cutOptCompFintype : Fintype (CutOptComp hd Q ε h p x w) := by
  classical exact Subtype.fintype _

/-- Footprint of a connected optional component in `Fin (x.t + 1)`. -/
def cutOptF (γ : CutOptComp hd Q ε h p x w) : Finset (Fin (x.t + 1)) :=
  Fibre.footprint L₀ γ.1.1.2

lemma cutOptF_nonempty (γ : CutOptComp hd Q ε h p x w) : (cutOptF hd Q ε h p x w γ).Nonempty :=
  (footprint_nonempty_iff L₀ γ.1.1.2).mpr γ.2.2.1

/-- Matrix output dart set of a connected optional component. -/
def cutOptQ (γ : CutOptComp hd Q ε h p x w) : Finset (D8.Dart x) :=
  matDarts x γ.1.1.2

/-- Exact complex weight of a connected optional component. -/
def cutOptW (γ : CutOptComp hd Q ε h p x w) : ℂ :=
  rawExact hd Q ε h p x w η a u z_v v θ γ.1.1.2

lemma mkDartGas_Zavoid_empty {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D]
    [DecidableEq Ω] (s : Finset Ω) (F : Ω → Finset ι) (hF : ∀ γ ∈ s, (F γ).Nonempty)
    (Q : Ω → Finset D) (w : Ω → ℂ) (B : Finset D) :
    (DartHardCore.mkDartGas s F hF Q w).Zavoid B ∅ = 1 :=
  DartHardCore.dartPartSum_empty s F hF Q w B

open Classical in
/-- Canonical `DartHardCore.DartGas` built from single connected optional components. -/
def cutOptGas : DartHardCore.DartGas (Fin (x.t + 1)) (D8.Dart x) (CutOptComp hd Q ε h p x w) :=
  DartHardCore.mkDartGas (univ : Finset (CutOptComp hd Q ε h p x w))
    (cutOptF hd Q ε h p x w) (fun γ _ => cutOptF_nonempty hd Q ε h p x w γ)
    (cutOptQ hd Q ε h p x w) (cutOptW hd Q ε h p x w η a u z_v v θ)

lemma mkDartGas_Zavoid_erase_site {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D]
    [DecidableEq Ω] (s : Finset Ω) (F : Ω → Finset ι) (hF : ∀ γ ∈ s, (F γ).Nonempty)
    (Q : Ω → Finset D) (w : Ω → ℂ) (B : Finset D) (i : ι) (S : Finset ι) :
    (DartHardCore.mkDartGas s F hF Q w).Zavoid B S -
      (DartHardCore.mkDartGas s F hF Q w).Zavoid B (S.erase i) =
      ∑ γ ∈ s.filter (fun γ => i ∈ F γ ∧ F γ ⊆ S ∧ Disjoint (Q γ) B),
        w γ * (DartHardCore.mkDartGas s F hF Q w).Zavoid (B ∪ Q γ) (S \ F γ) :=
  cut_dartPartSum_erase_site_avoid s F Q w B i S

lemma cutOptGas_Zavoid_empty (B : Finset (D8.Dart x)) :
    (cutOptGas hd Q ε h p x w η a u z_v v θ).Zavoid B ∅ = 1 := by
  classical
  exact mkDartGas_Zavoid_empty _ _ _ _ _ B

lemma cutOptGas_Zavoid_erase_site (B : Finset (D8.Dart x)) (i₀ : Fin (x.t + 1))
    (S : Finset (Fin (x.t + 1))) :
    (cutOptGas hd Q ε h p x w η a u z_v v θ).Zavoid B S -
      (cutOptGas hd Q ε h p x w η a u z_v v θ).Zavoid B (S.erase i₀) =
      ∑ γ ∈ (univ : Finset (CutOptComp hd Q ε h p x w)).filter
          (fun γ => i₀ ∈ cutOptF hd Q ε h p x w γ ∧ cutOptF hd Q ε h p x w γ ⊆ S ∧
            Disjoint (cutOptQ hd Q ε h p x w γ) B),
        cutOptW hd Q ε h p x w η a u z_v v θ γ *
          (cutOptGas hd Q ε h p x w η a u z_v v θ).Zavoid (B ∪ cutOptQ hd Q ε h p x w γ)
            (S \ cutOptF hd Q ε h p x w γ) := by
  classical
  exact mkDartGas_Zavoid_erase_site _ _ _ _ _ B i₀ S

open Classical in
/-- Exact dart-avoiding optional sum equality on every site set `S` and forbidden dart set `B`. -/
theorem cut_optional_avoid_eq_dartPartSum (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (S : Finset (Fin (x.t + 1))) (B : Finset (D8.Dart x)) :
    (∑ z ∈ (univ : Finset (Placed hd Q ε h p x w)).filter
        (fun z => isOpt L₀ p x z.1.2 ∧ Fibre.footprint L₀ z.1.2 ⊆ S ∧ Disjoint (matDarts x z.1.2) B),
      rawExact hd Q ε h p x w η a u z_v v θ z.1.2) =
      (cutOptGas hd Q ε h p x w η a u z_v v θ).Zavoid B S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S B with
  | ind k ih =>
    by_cases hSe : S = ∅
    · subst hSe
      rw [cutOptGas_Zavoid_empty hd Q ε h p x w η a u z_v v θ B]
      have huniq_nil : ∃! z : Placed hd Q ε h p x w, z.1.2 = [] := by
        obtain ⟨uE⟩ := empty_grouped_unique hd Q ε h p x hx w hw
        have hr : 1 ≤ p.R := hx.1
        have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
        let g0 := uE.default
        have hmem0 : (g0.val, ([] : List (Part d x.t))) ∈ Occurrence.placed L₀ p x w :=
          (Occurrence.placed_mem L₀ p x w).mpr
            ⟨⟨g0.property.1, Occurrence.split_of_compatible hd hr hg g0 rfl (Or.inl rfl)⟩, Or.inl rfl⟩
        refine ⟨⟨(g0.val, []), hmem0⟩, rfl, fun z hz => ?_⟩
        obtain ⟨bs, gz, hgz, hlay⟩ := placed_layout hd Q ε h p x w z
        rw [hz] at hlay
        have hbs : bs = [] := List.map_eq_nil_iff.mp hlay.symm
        subst hbs
        have hidx : z.1.1 = g0.val := by rw [← hgz]; exact congrArg Subtype.val (uE.uniq gz)
        exact Subtype.ext (Prod.ext hidx hz)
      obtain ⟨z0, hz0_nil, hz0_uniq⟩ := huniq_nil
      rw [Finset.sum_eq_single z0]
      · rw [hz0_nil, rawExact_nil]
      · intro z hz hne
        exfalso
        exact hne (hz0_uniq z ((Fibre.foot_empty L₀ z.1.2).mp (mem_filter.mp hz).2.2.1))
      · intro hnot
        exfalso
        apply hnot
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
        · rw [hz0_nil]; exact isOpt_nil L₀ p x
        · rw [hz0_nil]; exact Subset.rfl
        · rw [hz0_nil, matDarts_nil]; exact disjoint_empty_left B
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      let i₀ := S.min' hSne
      have hi₀ : i₀ ∈ S := S.min'_mem hSne
      set All := (univ : Finset (Placed hd Q ε h p x w)).filter
        (fun z => isOpt L₀ p x z.1.2 ∧ Fibre.footprint L₀ z.1.2 ⊆ S ∧ Disjoint (matDarts x z.1.2) B)
      have hsplit_all : ∑ z ∈ All, rawExact hd Q ε h p x w η a u z_v v θ z.1.2 =
          (∑ z ∈ All.filter (fun z => i₀ ∉ Fibre.footprint L₀ z.1.2),
            rawExact hd Q ε h p x w η a u z_v v θ z.1.2) +
          (∑ z ∈ All.filter (fun z => i₀ ∈ Fibre.footprint L₀ z.1.2),
            rawExact hd Q ε h p x w η a u z_v v θ z.1.2) := by
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not All (fun z => i₀ ∈ Fibre.footprint L₀ z.1.2) _).symm
      have hpart1 : (∑ z ∈ All.filter (fun z => i₀ ∉ Fibre.footprint L₀ z.1.2),
            rawExact hd Q ε h p x w η a u z_v v θ z.1.2) =
          (cutOptGas hd Q ε h p x w η a u z_v v θ).Zavoid B (S.erase i₀) := by
        have heq_set : All.filter (fun z => i₀ ∉ Fibre.footprint L₀ z.1.2) =
            (univ : Finset (Placed hd Q ε h p x w)).filter
              (fun z => isOpt L₀ p x z.1.2 ∧ Fibre.footprint L₀ z.1.2 ⊆ S.erase i₀ ∧
                Disjoint (matDarts x z.1.2) B) := by
          ext z
          simp only [All, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨⟨ho, hf, hdj⟩, hni⟩
            exact ⟨ho, fun s hs => mem_erase.mpr ⟨fun h => hni (h ▸ hs), hf hs⟩, hdj⟩
          · rintro ⟨ho, hf, hdj⟩
            exact ⟨⟨ho, hf.trans (erase_subset i₀ S), hdj⟩, fun hi => (mem_erase.mp (hf hi)).1 rfl⟩
        rw [heq_set]
        exact ih (S.erase i₀).card (by rw [← hn]; exact card_erase_lt_of_mem hi₀) (S.erase i₀) B rfl
      set Hit := All.filter (fun z => i₀ ∈ Fibre.footprint L₀ z.1.2)
      set Ts := S.powerset.filter (fun T => i₀ ∈ T)
      have hmaps : ∀ z ∈ Hit, cutReachSites L₀ z.1.2 {i₀} ∈ Ts := by
        intro z hz
        obtain ⟨hAll, _⟩ := mem_filter.mp hz
        have hfootS := (mem_filter.mp hAll).2.2.1
        refine mem_filter.mpr ⟨mem_powerset.mpr ?_,
          subset_cutReachSites L₀ z.1.2 {i₀} (mem_singleton_self i₀)⟩
        refine cutReachSites_subset_of_closed L₀ z.1.2 (singleton_subset_iff.mpr hi₀) fun I hI _ => ?_
        exact (footprint_subset_iff L₀ z.1.2 S).mp hfootS I hI
      have hpart2 : ∑ z ∈ Hit, rawExact hd Q ε h p x w η a u z_v v θ z.1.2 =
          ∑ γ ∈ (univ : Finset (CutOptComp hd Q ε h p x w)).filter
              (fun γ => i₀ ∈ cutOptF hd Q ε h p x w γ ∧ cutOptF hd Q ε h p x w γ ⊆ S ∧
                Disjoint (cutOptQ hd Q ε h p x w γ) B),
            cutOptW hd Q ε h p x w η a u z_v v θ γ *
              (cutOptGas hd Q ε h p x w η a u z_v v θ).Zavoid (B ∪ cutOptQ hd Q ε h p x w γ)
                (S \ cutOptF hd Q ε h p x w γ) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        have hmapsR : ∀ γ ∈ (univ : Finset (CutOptComp hd Q ε h p x w)).filter
            (fun γ => i₀ ∈ cutOptF hd Q ε h p x w γ ∧ cutOptF hd Q ε h p x w γ ⊆ S ∧
              Disjoint (cutOptQ hd Q ε h p x w γ) B),
            cutOptF hd Q ε h p x w γ ∈ Ts := by
          intro γ hγ
          obtain ⟨_, hiγ, hSγ, _⟩ := mem_filter.mp hγ
          exact mem_filter.mpr ⟨mem_powerset.mpr hSγ, hiγ⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmapsR]
        refine sum_congr rfl fun T hT => ?_
        obtain ⟨hTS, hiT⟩ := mem_filter.mp hT
        have hTS' : T ⊆ S := mem_powerset.mp hTS
        let Q_T : Part d x.t → Bool := fun I => decide (Fibre.sites L₀ I ⊆ T)
        have hQT_inv : ∀ I J, W2.PartEquiv L₀ p I J → Q_T I = Q_T J := fun I J hIJ => by
          have hs : Fibre.sites L₀ I = Fibre.sites L₀ J := by simp only [Fibre.sites, hIJ.recd]
          simp only [Q_T, hs]
        obtain ⟨e, he⟩ := placed_split_equiv hd Q ε h p x w hx hw θ Q_T hQT_inv
        have hcard_sdiff : (S \ T).card < k := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨sdiff_subset, fun hEq => (mem_sdiff.mp (hEq ▸ hi₀)).2 hiT⟩)
        have hrhs_T :
            (∑ γ ∈ ((univ : Finset (CutOptComp hd Q ε h p x w)).filter
                (fun γ => i₀ ∈ cutOptF hd Q ε h p x w γ ∧ cutOptF hd Q ε h p x w γ ⊆ S ∧
                  Disjoint (cutOptQ hd Q ε h p x w γ) B)).filter (fun γ => cutOptF hd Q ε h p x w γ = T),
              cutOptW hd Q ε h p x w η a u z_v v θ γ *
                (cutOptGas hd Q ε h p x w η a u z_v v θ).Zavoid (B ∪ cutOptQ hd Q ε h p x w γ)
                  (S \ cutOptF hd Q ε h p x w γ)) =
            ∑ pr ∈ ((univ : Finset (Placed hd Q ε h p x w)).filter
                (fun z₁ => isOpt L₀ p x z₁.1.2 ∧ CutConnected L₀ z₁.1.2 ∧
                  Fibre.footprint L₀ z₁.1.2 = T ∧ Disjoint (matDarts x z₁.1.2) B)) ×ˢ
                ((univ : Finset (Placed hd Q ε h p x w)).filter
                (fun z₂ => isOpt L₀ p x z₂.1.2 ∧ Fibre.footprint L₀ z₂.1.2 ⊆ S \ T ∧
                  Disjoint (matDarts x z₂.1.2) B)),
              if Disjoint (matDarts x pr.1.1.2) (matDarts x pr.2.1.2) then
                rawExact hd Q ε h p x w η a u z_v v θ pr.1.1.2 *
                  rawExact hd Q ε h p x w η a u z_v v θ pr.2.1.2
              else 0 := by
          rw [Finset.sum_product]
          refine Finset.sum_bij (fun γ _ => γ.1) ?_ ?_ ?_ ?_
          · intro γ hγ
            obtain ⟨hγ1, hFT⟩ := mem_filter.mp hγ
            obtain ⟨_, _, _, hdjB⟩ := mem_filter.mp hγ1
            exact mem_filter.mpr ⟨mem_univ _, γ.2.1, γ.2.2, hFT, hdjB⟩
          · intro γ₁ _ γ₂ _ heq; exact Subtype.ext heq
          · intro z₁ hz₁
            obtain ⟨_, ho1, hc1, hFT, hdjB⟩ := mem_filter.mp hz₁
            refine ⟨⟨z₁, ho1, hc1⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_, hdjB⟩, hFT⟩, rfl⟩
            · change i₀ ∈ Fibre.footprint L₀ z₁.1.2; rw [hFT]; exact hiT
            · change Fibre.footprint L₀ z₁.1.2 ⊆ S; rw [hFT]; exact hTS'
          · intro γ hγ
            have hFT : cutOptF hd Q ε h p x w γ = T := (mem_filter.mp hγ).2
            rw [hFT, ← ih (S \ T).card hcard_sdiff (S \ T) (B ∪ cutOptQ hd Q ε h p x w γ) rfl,
              Finset.mul_sum, ← Finset.sum_filter]
            refine sum_congr ?_ fun z₂ _ => rfl
            ext z₂
            simp only [mem_filter, mem_univ, true_and, cutOptQ, disjoint_union_right]
            exact ⟨fun ⟨ho, hf, hB, hQ⟩ => ⟨⟨ho, hf, hB⟩, hQ.symm⟩,
              fun ⟨⟨ho, hf, hB⟩, hQ⟩ => ⟨ho, hf, hB, hQ.symm⟩⟩
        rw [hrhs_T]
        have hspl_of : ∀ z ∈ Hit.filter (fun z => cutReachSites L₀ z.1.2 {i₀} = T),
            Splittable hd Q ε h p x w Q_T z := by
          intro z hz
          obtain ⟨hHz, hreq⟩ := mem_filter.mp hz
          obtain ⟨hAll, _⟩ := mem_filter.mp hHz
          have hopt_z := (mem_filter.mp hAll).2.1
          refine ⟨disjoint_left.mpr fun s hs1 hs2 => ?_, fun I hI _ => ?_⟩
          · obtain ⟨I₁, hI₁, hsI₁⟩ := (mem_footprint_iff L₀ _ s).mp hs1
            obtain ⟨I₂, hI₂, hsI₂⟩ := (mem_footprint_iff L₀ _ s).mp hs2
            have h1 : Fibre.sites L₀ I₁ ⊆ T := of_decide_eq_true (List.mem_filter.mp hI₁).2
            have h2 : ¬ Fibre.sites L₀ I₂ ⊆ T := by
              have := (List.mem_filter.mp hI₂).2; simpa [Q_T] using this
            rcases cutReachSites_splits L₀ z.1.2 {i₀} (List.mem_filter.mp hI₂).1 with h | hdj
            · exact h2 (hreq ▸ h)
            · exact disjoint_left.mp hdj hsI₂ (hreq.symm ▸ h1 hsI₁)
          · rw [(hopt_z I hI).1]; decide
        refine Finset.sum_bij (fun z hz => (e ⟨z, hspl_of z hz⟩).1) ?_ ?_ ?_ ?_
        · intro z hz
          obtain ⟨hHz, hreq⟩ := mem_filter.mp hz
          obtain ⟨hAll, hi_z⟩ := mem_filter.mp hHz
          obtain ⟨_, hopt_z, hfootS, hdjB⟩ := mem_filter.mp hAll
          have hspec := he ⟨z, hspl_of z hz⟩
          dsimp only at hspec
          obtain ⟨hperm, hs1, hs2, hfoot_u, hdart_u⟩ := hspec
          have hrc := cutReachSites_component_connected L₀ z.1.2 i₀ hi_z
          rw [hreq] at hrc
          have hfoot1 : Fibre.footprint L₀ (e ⟨z, hspl_of z hz⟩).1.1.1.2 = T := by
            rw [← footprint_of_forall2_sites hs1]; exact hrc.1
          have hconn1 : CutConnected L₀ (e ⟨z, hspl_of z hz⟩).1.1.1.2 :=
            (cutConnected_of_forall2_sites hs1).mp hrc.2
          have hopt1 : isOpt L₀ p x (e ⟨z, hspl_of z hz⟩).1.1.1.2 :=
            (isOpt_of_forall2_sites hs1).mp fun I hI => hopt_z I (List.mem_filter.mp hI).1
          have hopt2 : isOpt L₀ p x (e ⟨z, hspl_of z hz⟩).1.2.1.2 :=
            (isOpt_of_forall2_sites hs2).mp fun I hI => hopt_z I (List.mem_filter.mp hI).1
          have hdj12 := (e ⟨z, hspl_of z hz⟩).2.1
          rw [hfoot1] at hdj12
          have hfoot2 : Fibre.footprint L₀ (e ⟨z, hspl_of z hz⟩).1.2.1.2 ⊆ S \ T := by
            intro s hs
            refine mem_sdiff.mpr ⟨hfootS (hfoot_u.symm ▸ mem_union_right _ hs),
              fun hsT => disjoint_left.mp hdj12 hsT hs⟩
          rw [hdart_u, disjoint_union_left] at hdjB
          exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hopt1, hconn1, hfoot1, hdjB.1⟩,
            mem_filter.mpr ⟨mem_univ _, hopt2, hfoot2, hdjB.2⟩⟩
        · intro z₁ hz₁ z₂ hz₂ heq
          exact congrArg Subtype.val (e.injective (Subtype.ext heq))
        · intro ⟨z₁, z₂⟩ hpr
          obtain ⟨hz₁, hz₂⟩ := mem_product.mp hpr
          obtain ⟨_, ho1, hc1, hfoot1, hdjB1⟩ := mem_filter.mp hz₁
          obtain ⟨_, ho2, hfoot2, hdjB2⟩ := mem_filter.mp hz₂
          have hmg : Mergeable hd Q ε h p x w Q_T z₁ z₂ := by
            refine ⟨?_, ?_, ?_⟩
            · rw [hfoot1]
              exact disjoint_left.mpr fun s hsT hs2 => (mem_sdiff.mp (hfoot2 hs2)).2 hsT
            · intro I hI
              exact decide_eq_true (hfoot1 ▸ (footprint_subset_iff L₀ z₁.1.2 _).mp Subset.rfl I hI)
            · intro I hI
              refine ⟨decide_eq_false fun hsub => ?_, by rw [(ho2 I hI).1]; decide⟩
              obtain ⟨s, hs⟩ := sites_nonempty L₀ I
              exact (mem_sdiff.mp (hfoot2 ((mem_footprint_iff L₀ z₂.1.2 s).mpr ⟨I, hI, hs⟩))).2 (hsub hs)
          let z := e.symm ⟨(z₁, z₂), hmg⟩
          have hspec := he z
          rw [e.apply_symm_apply] at hspec
          dsimp only at hspec
          obtain ⟨hperm, hs1, hs2, hfoot_u, hdart_u⟩ := hspec
          have hopt_z : isOpt L₀ p x z.1.1.2 := by
            intro I hI
            rcases List.mem_append.mp (hperm.subset hI) with h1 | h2
            · exact (isOpt_of_forall2_sites hs1).mpr ho1 I h1
            · exact (isOpt_of_forall2_sites hs2).mpr ho2 I h2
          have hfootS : Fibre.footprint L₀ z.1.1.2 ⊆ S := by
            rw [hfoot_u, hfoot1]
            exact union_subset hTS' (hfoot2.trans sdiff_subset)
          have hdjB : Disjoint (matDarts x z.1.1.2) B := by
            rw [hdart_u]; exact disjoint_union_left.mpr ⟨hdjB1, hdjB2⟩
          have hi_z : i₀ ∈ Fibre.footprint L₀ z.1.1.2 := by
            rw [hfoot_u, hfoot1]; exact mem_union_left _ hiT
          have hreq : cutReachSites L₀ z.1.1.2 {i₀} = T := by
            refine cutReachSites_eq_of_connected_split L₀ z.1.1.2 T i₀ hiT
              ((footprint_of_forall2_sites hs1).trans hfoot1)
              ((cutConnected_of_forall2_sites hs1).mpr hc1) ?_
            rw [footprint_of_forall2_sites hs2]
            exact disjoint_left.mpr fun s hsT hs2 => (mem_sdiff.mp (hfoot2 hs2)).2 hsT
          exact ⟨z.1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hopt_z, hfootS, hdjB⟩, hi_z⟩, hreq⟩,
            congrArg Subtype.val (e.apply_symm_apply ⟨(z₁, z₂), hmg⟩)⟩
        · intro z hz
          have hspec := he ⟨z, hspl_of z hz⟩
          dsimp only at hspec
          obtain ⟨hperm, hs1, hs2, _, _⟩ := hspec
          have hopt_z := (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2.1
          have hopt2 : isOpt L₀ p x (e ⟨z, hspl_of z hz⟩).1.2.1.2 :=
            (isOpt_of_forall2_sites hs2).mp fun I hI => hopt_z I (List.mem_filter.mp hI).1
          exact rawExact_mul_of_perm_darts hd Q ε h p x w η a u z_v v θ hopt2 hperm hs1 hs2
      rw [hsplit_all, hpart1, hpart2,
        ← cutOptGas_Zavoid_erase_site hd Q ε h p x w η a u z_v v θ B i₀ S]
      ring

/-- **Exact `mkDartGas` representation of `Fibre.optional`**:
for every site set `S ⊆ Fin (x.t + 1)`, `Fibre.optional S = (cutOptGas ...).Z S`. -/
theorem cut_optional_eq_mkDartGas (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (S : Finset (Fin (x.t + 1))) :
    Fibre.optional hd Q ε h p x w η a u z_v v θ S =
      (cutOptGas hd Q ε h p x w η a u z_v v θ).Z S := by
  classical
  rw [optional_eq_isOpt hd Q ε h p x w η a u z_v v θ hx hw S]
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨ePl, hePl⟩ := Occurrence.placements L₀ p x w hr hg
  rw [← (cutOptGas hd Q ε h p x w η a u z_v v θ).hZavoid_empty S,
    ← cut_optional_avoid_eq_dartPartSum hd Q ε h p x w η a u z_v v θ hx hw S ∅]
  refine Finset.sum_bij (fun i _ => ePl i) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨_, ho, hf⟩ := mem_filter.mp hi
    rw [← hePl i] at ho hf
    exact mem_filter.mpr ⟨mem_univ _, ho, hf, disjoint_empty_right _⟩
  · intro i₁ _ i₂ _ heq; exact ePl.injective heq
  · intro z hz
    obtain ⟨_, ho, hf, _⟩ := mem_filter.mp hz
    refine ⟨ePl.symm z, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ePl.apply_symm_apply z⟩
    · rw [← hePl (ePl.symm z), ePl.apply_symm_apply]; exact ho
    · rw [← hePl (ePl.symm z), ePl.apply_symm_apply]; exact hf
  · intro i _
    rw [raw_eq_rawExact hd Q ε h p x w η a u z_v v θ hx hw i, hePl i]

open Classical in
/-- **`Connected.exponent` upper bound for `Fibre.optional` from `(W2)` + `DartHardCore`**. -/
theorem cut_optional_exponent_le (hx : OK (L₀).K ε p x) (hw : x.P.live w) {δ α : ℝ}
    (hδ : 0 < δ) (hα0 : 0 ≤ α)
    (hα : ∀ q : D8.Dart x,
      ∑ γ ∈ (univ : Finset (CutOptComp hd Q ε h p x w)).filter (fun γ => q ∈ cutOptQ hd Q ε h p x w γ),
        ‖cutOptW hd Q ε h p x w η a u z_v v θ γ‖ *
          Real.exp (δ * ((cutOptF hd Q ε h p x w γ).card : ℝ)) *
          (1 + α) ^ (cutOptQ hd Q ε h p x w γ).card ≤ α) :
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z_v v θ) δ ≤
      (∑ γ : CutOptComp hd Q ε h p x w, cutOptW hd Q ε h p x w η a u z_v v θ γ).re +
      (∑ γ : CutOptComp hd Q ε h p x w,
        ‖cutOptW hd Q ε h p x w η a u z_v v θ γ‖ *
          Real.exp (δ * ((cutOptF hd Q ε h p x w γ).card : ℝ)) *
          ((1 + α) ^ (cutOptQ hd Q ε h p x w γ).card - 1)) +
      SCCube.b20C δ * ∑ i : Fin (x.t + 1),
        (∑ γ ∈ (univ : Finset (CutOptComp hd Q ε h p x w)).filter (fun γ => i ∈ cutOptF hd Q ε h p x w γ),
          ‖cutOptW hd Q ε h p x w η a u z_v v θ γ‖ *
            Real.exp (δ * ((cutOptF hd Q ε h p x w γ).card : ℝ)) *
            (1 + α) ^ (cutOptQ hd Q ε h p x w γ).card) ^ 2 := by
  have hfun : Fibre.optional hd Q ε h p x w η a u z_v v θ =
      (cutOptGas hd Q ε h p x w η a u z_v v θ).Z :=
    funext fun S => cut_optional_eq_mkDartGas hd Q ε h p x w η a u z_v v θ hx hw S
  rw [hfun]
  exact DartHardCore.mkDartGas_exponent_le (univ : Finset (CutOptComp hd Q ε h p x w))
    (cutOptF hd Q ε h p x w) (fun γ _ => cutOptF_nonempty hd Q ε h p x w γ)
    (cutOptQ hd Q ε h p x w) (cutOptW hd Q ε h p x w η a u z_v v θ) hδ hα0 hα

end OptionalGas

/-! ## 3. Exact `DartHardCoreForm` factorization of `Fibre.restrict D k` -/

section RestrictCut
variable {d m : ℕ}

/-- Sites of all non-optional parts in `c`. -/
def cutNonOptSites (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) :
    Finset (Fin (x.t + 1)) := by
  classical
  exact Fibre.footprint L (c.filter fun I => !decide (isOptPart L p x I))

/-- Site-reachability closure of all non-optional parts in `c`. -/
def cutReqClosure (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) :
    Finset (Fin (x.t + 1)) :=
  cutReachSites L c (cutNonOptSites L p x c)

/-- A placement is purely required if every part lies in a `Fibre.sites`-connected component
containing at least one non-optional part. -/
def CutPureReq (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) : Prop :=
  Fibre.footprint L c ⊆ cutReqClosure L p x c

lemma cutNonOptSites_subset_footprint (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) :
    cutNonOptSites L p x c ⊆ Fibre.footprint L c := by
  classical
  rw [cutNonOptSites, footprint_subset_iff]
  intro I hI s hs
  exact (mem_footprint_iff L c s).mpr ⟨I, (List.mem_filter.mp hI).1, hs⟩

lemma cutReqClosure_subset_footprint (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) :
    cutReqClosure L p x c ⊆ Fibre.footprint L c :=
  cutReachSites_subset_of_closed L c (cutNonOptSites_subset_footprint L p x c) fun I hI _ =>
    (footprint_subset_iff L c _).mp Subset.rfl I hI

lemma cutNonOptSites_of_forall2_sites {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (altAgy.PartEquiv L p x w) c₁ c₂) :
    cutNonOptSites L p x c₁ = cutNonOptSites L p x c₂ := by
  classical
  ext s
  simp only [cutNonOptSites, mem_footprint_iff, List.mem_filter, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨I, ⟨hI, hno⟩, hsI⟩
    obtain ⟨J, hJ, hIJ⟩ := forall2_mem_left h hI
    have hs : Fibre.sites L I = Fibre.sites L J := by simp [Fibre.sites, hIJ.recd]
    have ho : isOptPart L p x I ↔ isOptPart L p x J := by
      have h2 := isOpt_of_forall2_sites (List.Forall₂.cons hIJ List.Forall₂.nil)
      simp only [isOpt, List.mem_singleton, forall_eq] at h2
      exact h2
    exact ⟨J, ⟨hJ, fun hj => hno (ho.mpr hj)⟩, hs ▸ hsI⟩
  · rintro ⟨J, ⟨hJ, hno⟩, hsJ⟩
    obtain ⟨I, hI, hIJ⟩ := forall2_mem_right h hJ
    have hs : Fibre.sites L I = Fibre.sites L J := by simp [Fibre.sites, hIJ.recd]
    have ho : isOptPart L p x I ↔ isOptPart L p x J := by
      have h2 := isOpt_of_forall2_sites (List.Forall₂.cons hIJ List.Forall₂.nil)
      simp only [isOpt, List.mem_singleton, forall_eq] at h2
      exact h2
    exact ⟨I, ⟨hI, fun hi => hno (ho.mp hi)⟩, hs.symm ▸ hsJ⟩

lemma cutPureReq_of_forall2_sites {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (altAgy.PartEquiv L p x w) c₁ c₂) :
    CutPureReq L p x c₁ ↔ CutPureReq L p x c₂ := by
  unfold CutPureReq cutReqClosure
  rw [footprint_of_forall2_sites h, cutNonOptSites_of_forall2_sites h,
    cutReachSites_of_forall2_sites h]

lemma cutReqClosure_split_props (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) :
    let T := cutReqClosure L p x c
    let Q_T : Part d x.t → Bool := fun I => decide (Fibre.sites L I ⊆ T)
    Fibre.footprint L (c.filter Q_T) = T ∧
    CutPureReq L p x (c.filter Q_T) ∧
    isOpt L p x (c.filter fun I => !Q_T I) ∧
    Disjoint T (Fibre.footprint L (c.filter fun I => !Q_T I)) := by
  classical
  dsimp only
  set T := cutReqClosure L p x c
  set Q_T : Part d x.t → Bool := fun I => decide (Fibre.sites L I ⊆ T)
  have hsub_T : Fibre.footprint L (c.filter Q_T) ⊆ T := by
    rw [footprint_subset_iff]
    intro I hI
    exact of_decide_eq_true (List.mem_filter.mp hI).2
  have hnonOpt_sub_Q : ∀ I ∈ c, ¬ isOptPart L p x I → I ∈ c.filter Q_T := by
    intro I hI hno
    refine List.mem_filter.mpr ⟨hI, decide_eq_true fun s hs => ?_⟩
    refine subset_cutReachSites L c (cutNonOptSites L p x c) ?_
    exact (mem_footprint_iff L _ s).mpr
      ⟨I, List.mem_filter.mpr ⟨hI, by simp [hno]⟩, hs⟩
  have hT_sub_foot : T ⊆ Fibre.footprint L (c.filter Q_T) := by
    refine cutReachSites_subset_of_closed L c ?_ ?_
    · intro s hs
      obtain ⟨I, hI, hsI⟩ := (mem_footprint_iff L _ s).mp hs
      obtain ⟨hIc, hno⟩ := List.mem_filter.mp hI
      have hno' : ¬ isOptPart L p x I := by simpa using hno
      exact (mem_footprint_iff L _ s).mpr ⟨I, hnonOpt_sub_Q I hIc hno', hsI⟩
    · intro I hI hnd
      rcases cutReachSites_splits L c (cutNonOptSites L p x c) hI with hIT | hdj
      · intro s hs
        exact (mem_footprint_iff L _ s).mpr ⟨I, List.mem_filter.mpr ⟨hI, decide_eq_true hIT⟩, hs⟩
      · exact (hnd (hdj.mono_right hsub_T)).elim
  have hfoot1 : Fibre.footprint L (c.filter Q_T) = T := Subset.antisymm hsub_T hT_sub_foot
  have hnonOpt_sub : cutNonOptSites L p x c ⊆ cutNonOptSites L p x (c.filter Q_T) := by
    intro s hs
    obtain ⟨I, hI, hsI⟩ := (mem_footprint_iff L _ s).mp hs
    obtain ⟨hIc, hno⟩ := List.mem_filter.mp hI
    have hno' : ¬ isOptPart L p x I := by simpa using hno
    exact (mem_footprint_iff L _ s).mpr
      ⟨I, List.mem_filter.mpr ⟨hnonOpt_sub_Q I hIc hno', hno⟩, hsI⟩
  have hpure1 : CutPureReq L p x (c.filter Q_T) := by
    unfold CutPureReq
    rw [hfoot1]
    refine cutReachSites_subset_of_closed L c
      (hnonOpt_sub.trans (subset_cutReachSites L (c.filter Q_T) _)) fun I hI hnd => ?_
    have hS1_sub_T : cutReqClosure L p x (c.filter Q_T) ⊆ T :=
      (cutReqClosure_subset_footprint L p x (c.filter Q_T)).trans hfoot1.le
    have hIT : Fibre.sites L I ⊆ T := by
      rcases cutReachSites_splits L c (cutNonOptSites L p x c) hI with h | hdj
      · exact h
      · exact (hnd (hdj.mono_right hS1_sub_T)).elim
    have hIQ : I ∈ c.filter Q_T := List.mem_filter.mpr ⟨hI, decide_eq_true hIT⟩
    rcases cutReachSites_splits L (c.filter Q_T) (cutNonOptSites L p x (c.filter Q_T)) hIQ with h | hdj
    · exact h
    · exact (hnd hdj).elim
  have hopt2 : isOpt L p x (c.filter fun I => !Q_T I) := by
    intro I hI
    obtain ⟨hIc, hQF⟩ := List.mem_filter.mp hI
    by_contra hno
    have hQT : Q_T I = true := (List.mem_filter.mp (hnonOpt_sub_Q I hIc hno)).2
    simp [hQT] at hQF
  have hdj : Disjoint T (Fibre.footprint L (c.filter fun I => !Q_T I)) := by
    refine disjoint_left.mpr fun s hsT hs2 => ?_
    obtain ⟨I, hI, hsI⟩ := (mem_footprint_iff L _ s).mp hs2
    obtain ⟨hIc, hQF⟩ := List.mem_filter.mp hI
    have hnotSub : ¬ Fibre.sites L I ⊆ T := by simpa [Q_T] using hQF
    rcases cutReachSites_splits L c (cutNonOptSites L p x c) hIc with h | hdj'
    · exact hnotSub h
    · exact disjoint_left.mp hdj' hsI hsT
  exact ⟨hfoot1, hpure1, hopt2, hdj⟩

lemma cutReqClosure_eq_of_split (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t))
    (T : Finset (Fin (x.t + 1)))
    (hfoot1 : Fibre.footprint L (c.filter fun I => decide (Fibre.sites L I ⊆ T)) = T)
    (hpure1 : CutPureReq L p x (c.filter fun I => decide (Fibre.sites L I ⊆ T)))
    (hopt2 : isOpt L p x (c.filter fun I => !decide (Fibre.sites L I ⊆ T)))
    (hdj : Disjoint T (Fibre.footprint L (c.filter fun I => !decide (Fibre.sites L I ⊆ T)))) :
    cutReqClosure L p x c = T := by
  classical
  let Q_T : Part d x.t → Bool := fun I => decide (Fibre.sites L I ⊆ T)
  have hnonOpt_eq : cutNonOptSites L p x c = cutNonOptSites L p x (c.filter Q_T) := by
    ext s
    simp only [cutNonOptSites, mem_footprint_iff, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨I, ⟨hIm, hno⟩, hsI⟩
      cases hQI : Q_T I with
      | true => exact ⟨I, ⟨⟨hIm, hQI⟩, hno⟩, hsI⟩
      | false =>
        have hnot : ¬ Fibre.sites L I ⊆ T := by simpa [Q_T] using hQI
        exact (hno (hopt2 I (List.mem_filter.mpr ⟨hIm, by simp [hnot]⟩))).elim
    · rintro ⟨I, ⟨⟨hIm, _⟩, hno⟩, hsI⟩
      exact ⟨I, ⟨hIm, hno⟩, hsI⟩
  have hsub : cutReqClosure L p x c ⊆ T := by
    unfold cutReqClosure
    rw [hnonOpt_eq]
    refine cutReachSites_subset_of_closed L c
      ((cutNonOptSites_subset_footprint L p x _).trans hfoot1.le) fun I hI hnd => ?_
    by_cases hIT : Fibre.sites L I ⊆ T
    · exact hIT
    · exfalso
      have hI2 : I ∈ c.filter (fun J => !Q_T J) := List.mem_filter.mpr ⟨hI, by simp [Q_T, hIT]⟩
      exact hnd (disjoint_left.mpr fun s hsI hsT =>
        disjoint_left.mp hdj hsT ((mem_footprint_iff L _ s).mpr ⟨I, hI2, hsI⟩))
  have hsup : T ⊆ cutReqClosure L p x c := by
    rw [← hfoot1]
    refine hpure1.trans ?_
    unfold cutReqClosure
    rw [hnonOpt_eq]
    exact cutReachSites_mono_list L (fun I hI => (List.mem_filter.mp hI).1) _
  exact Subset.antisymm hsub hsup

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z_v v : ℂ) (θ : Fin x.t → Fin m)

local notation "L₀" => (plan hd Q ε h)

/-- Purely-required placed configurations. -/
abbrev CutPlacedReq := { z : Placed hd Q ε h p x w // CutPureReq L₀ p x z.1.2 }

noncomputable instance cutPlacedReqFintype : Fintype (CutPlacedReq hd Q ε h p x w) := by
  classical exact Subtype.fintype _

open Classical in
/-- **Exact `DartHardCoreForm` representation of `Fibre.restrict D k`** over purely-required
placed configurations `CutPlacedReq(D, k)` relative to `cutOptGas`. -/
theorem cut_restrict_dartHardCore (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    DartHardCore.DartHardCoreForm (cutOptGas hd Q ε h p x w η a u z_v v θ)
      ((univ : Finset (CutPlacedReq hd Q ε h p x w)).filter
        (fun r => sigOf L₀ p x w r.1.1.2 = D ∧ Copies.key L₀ p x.P w r.1.1.2 = k))
      (fun r => Fibre.footprint L₀ r.1.1.2)
      (fun r => matDarts x r.1.1.2)
      (fun r => rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2)
      (Fibre.restrict hd Q ε h p x w η a u z_v v θ D k) := by
  intro S
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨ePl, hePl⟩ := Occurrence.placements L₀ p x w hr hg
  set All := (univ : Finset (Placed hd Q ε h p x w)).filter
    (fun z => Copies.key L₀ p x.P w z.1.2 = k ∧ sigOf L₀ p x w z.1.2 = D ∧
      Fibre.footprint L₀ z.1.2 ⊆ S)
  have hLHS : Fibre.restrict hd Q ε h p x w η a u z_v v θ D k S =
      ∑ z ∈ All, rawExact hd Q ε h p x w η a u z_v v θ z.1.2 := by
    unfold Fibre.restrict
    refine Finset.sum_bij (fun i _ => ePl i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨h1, hfoot⟩ := mem_filter.mp hi
      obtain ⟨h2, hsig⟩ := mem_filter.mp h1
      obtain ⟨_, hkey⟩ := mem_filter.mp h2
      have hkey' : Copies.key L₀ p x.P w (ePl i).1.2 = k := by rw [hePl i]; exact hkey
      have hsig' : sigOf L₀ p x w (ePl i).1.2 = D := by rw [hePl i]; exact hsig
      have hfoot' : Fibre.footprint L₀ (ePl i).1.2 ⊆ S := by rw [hePl i]; exact hfoot
      exact mem_filter.mpr ⟨mem_univ _, hkey', hsig', hfoot'⟩
    · intro i₁ _ i₂ _ heq; exact ePl.injective heq
    · intro z hz
      obtain ⟨_, hkey, hsig, hfoot⟩ := mem_filter.mp hz
      refine ⟨ePl.symm z, ?_, ePl.apply_symm_apply z⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
      · change Copies.key L₀ p x.P w _ = k
        rw [← hePl (ePl.symm z), ePl.apply_symm_apply]; exact hkey
      · change sigOf L₀ p x w _ = D
        rw [← hePl (ePl.symm z), ePl.apply_symm_apply]; exact hsig
      · rw [← hePl (ePl.symm z), ePl.apply_symm_apply]; exact hfoot
    · intro i _
      rw [raw_eq_rawExact hd Q ε h p x w η a u z_v v θ hx hw i, hePl i]
  rw [hLHS]
  have hmapsL : ∀ z ∈ All, cutReqClosure L₀ p x z.1.2 ∈ S.powerset := fun z hz =>
    mem_powerset.mpr ((cutReqClosure_subset_footprint L₀ p x z.1.2).trans (mem_filter.mp hz).2.2.2)
  have hmapsR : ∀ r ∈ ((univ : Finset (CutPlacedReq hd Q ε h p x w)).filter
      (fun r => sigOf L₀ p x w r.1.1.2 = D ∧ Copies.key L₀ p x.P w r.1.1.2 = k)).filter
        (fun r => Fibre.footprint L₀ r.1.1.2 ⊆ S),
      Fibre.footprint L₀ r.1.1.2 ∈ S.powerset := fun r hr =>
    mem_powerset.mpr (mem_filter.mp hr).2
  rw [← Finset.sum_fiberwise_of_maps_to hmapsL, ← Finset.sum_fiberwise_of_maps_to hmapsR]
  refine sum_congr rfl fun T hT => ?_
  have hTS : T ⊆ S := mem_powerset.mp hT
  let Q_T : Part d x.t → Bool := fun I => decide (Fibre.sites L₀ I ⊆ T)
  have hQT_inv : ∀ I J, W2.PartEquiv L₀ p I J → Q_T I = Q_T J := fun I J hIJ => by
    have hs : Fibre.sites L₀ I = Fibre.sites L₀ J := by simp only [Fibre.sites, hIJ.recd]
    simp only [Q_T, hs]
  obtain ⟨e, he⟩ := placed_split_equiv hd Q ε h p x w hx hw θ Q_T hQT_inv
  have hrhs_T :
      (∑ r ∈ (((univ : Finset (CutPlacedReq hd Q ε h p x w)).filter
          (fun r => sigOf L₀ p x w r.1.1.2 = D ∧ Copies.key L₀ p x.P w r.1.1.2 = k)).filter
            (fun r => Fibre.footprint L₀ r.1.1.2 ⊆ S)).filter
            (fun r => Fibre.footprint L₀ r.1.1.2 = T),
        rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2 *
          (cutOptGas hd Q ε h p x w η a u z_v v θ).Zavoid (matDarts x r.1.1.2)
            (S \ Fibre.footprint L₀ r.1.1.2)) =
      ∑ pr ∈ ((univ : Finset (Placed hd Q ε h p x w)).filter
          (fun z₁ => CutPureReq L₀ p x z₁.1.2 ∧ sigOf L₀ p x w z₁.1.2 = D ∧
            Copies.key L₀ p x.P w z₁.1.2 = k ∧ Fibre.footprint L₀ z₁.1.2 = T)) ×ˢ
          ((univ : Finset (Placed hd Q ε h p x w)).filter
          (fun z₂ => isOpt L₀ p x z₂.1.2 ∧ Fibre.footprint L₀ z₂.1.2 ⊆ S \ T)),
        if Disjoint (matDarts x pr.1.1.2) (matDarts x pr.2.1.2) then
          rawExact hd Q ε h p x w η a u z_v v θ pr.1.1.2 *
            rawExact hd Q ε h p x w η a u z_v v θ pr.2.1.2
        else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hr1, hFT⟩ := mem_filter.mp hr
      obtain ⟨hr2, _⟩ := mem_filter.mp hr1
      obtain ⟨_, hsig, hkey⟩ := mem_filter.mp hr2
      exact mem_filter.mpr ⟨mem_univ _, r.2, hsig, hkey, hFT⟩
    · intro r₁ _ r₂ _ heq; exact Subtype.ext heq
    · intro z₁ hz₁
      obtain ⟨_, hp1, hsig, hkey, hFT⟩ := mem_filter.mp hz₁
      exact ⟨⟨z₁, hp1⟩, mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hsig, hkey⟩, hFT ▸ hTS⟩, hFT⟩, rfl⟩
    · intro r hr
      have hFT : Fibre.footprint L₀ r.1.1.2 = T := (mem_filter.mp hr).2
      rw [hFT, ← cut_optional_avoid_eq_dartPartSum hd Q ε h p x w η a u z_v v θ hx hw (S \ T)
        (matDarts x r.1.1.2), Finset.mul_sum, ← Finset.sum_filter]
      refine sum_congr ?_ fun z₂ _ => rfl
      ext z₂
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨ho, hf, hdj⟩ => ⟨⟨ho, hf⟩, hdj.symm⟩, fun ⟨⟨ho, hf⟩, hdj⟩ => ⟨ho, hf, hdj.symm⟩⟩
  rw [hrhs_T]
  have hspl_of : ∀ z ∈ All.filter (fun z => cutReqClosure L₀ p x z.1.2 = T),
      Splittable hd Q ε h p x w Q_T z := by
    intro z hz
    have hreq : cutReqClosure L₀ p x z.1.2 = T := (mem_filter.mp hz).2
    have hprops := cutReqClosure_split_props L₀ p x z.1.2
    rw [hreq] at hprops
    refine ⟨hprops.1.symm ▸ hprops.2.2.2, fun I hI hQT => ?_⟩
    have hI2 : I ∈ z.1.2.filter (fun J => !Q_T J) := List.mem_filter.mpr ⟨hI, by simp [hQT]⟩
    rw [(hprops.2.2.1 I hI2).1]; decide
  refine Finset.sum_bij (fun z hz => (e ⟨z, hspl_of z hz⟩).1) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hAll, hreq⟩ := mem_filter.mp hz
    obtain ⟨_, hkey, hsig, hfootS⟩ := mem_filter.mp hAll
    have hspec := he ⟨z, hspl_of z hz⟩
    dsimp only at hspec
    obtain ⟨hperm, hs1, hs2, hfoot_u, _⟩ := hspec
    have hprops := cutReqClosure_split_props L₀ p x z.1.2
    rw [hreq] at hprops
    have hfoot1 : Fibre.footprint L₀ (e ⟨z, hspl_of z hz⟩).1.1.1.2 = T := by
      rw [← footprint_of_forall2_sites hs1]; exact hprops.1
    have hpure1 : CutPureReq L₀ p x (e ⟨z, hspl_of z hz⟩).1.1.1.2 :=
      (cutPureReq_of_forall2_sites hs1).mp hprops.2.1
    have hopt2 : isOpt L₀ p x (e ⟨z, hspl_of z hz⟩).1.2.1.2 :=
      (isOpt_of_forall2_sites hs2).mp hprops.2.2.1
    have hkey1 : Copies.key L₀ p x.P w (e ⟨z, hspl_of z hz⟩).1.1.1.2 = k :=
      (key_of_sublist_opt L₀ p x w hopt2 hs1 hs2 Q_T rfl rfl).symm.trans hkey
    have hsig1 : sigOf L₀ p x w (e ⟨z, hspl_of z hz⟩).1.1.1.2 = D :=
      (sigOf_of_sublist_opt L₀ p x w hopt2 hs1 hs2 Q_T rfl rfl).symm.trans hsig
    have hdj12 := (e ⟨z, hspl_of z hz⟩).2.1
    rw [hfoot1] at hdj12
    have hfoot2 : Fibre.footprint L₀ (e ⟨z, hspl_of z hz⟩).1.2.1.2 ⊆ S \ T := fun s hs =>
      mem_sdiff.mpr ⟨hfootS (hfoot_u.symm ▸ mem_union_right _ hs),
        fun hsT => disjoint_left.mp hdj12 hsT hs⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpure1, hsig1, hkey1, hfoot1⟩,
      mem_filter.mpr ⟨mem_univ _, hopt2, hfoot2⟩⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  · intro ⟨z₁, z₂⟩ hpr
    obtain ⟨hz₁, hz₂⟩ := mem_product.mp hpr
    obtain ⟨_, hp1, hsig1, hkey1, hfoot1⟩ := mem_filter.mp hz₁
    obtain ⟨_, ho2, hfoot2⟩ := mem_filter.mp hz₂
    have hmg : Mergeable hd Q ε h p x w Q_T z₁ z₂ := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hfoot1]
        exact disjoint_left.mpr fun s hsT hs2 => (mem_sdiff.mp (hfoot2 hs2)).2 hsT
      · intro I hI
        exact decide_eq_true (hfoot1 ▸ (footprint_subset_iff L₀ z₁.1.2 _).mp Subset.rfl I hI)
      · intro I hI
        refine ⟨decide_eq_false fun hsub => ?_, by rw [(ho2 I hI).1]; decide⟩
        obtain ⟨s, hs⟩ := sites_nonempty L₀ I
        exact (mem_sdiff.mp (hfoot2 ((mem_footprint_iff L₀ z₂.1.2 s).mpr ⟨I, hI, hs⟩))).2 (hsub hs)
    let z := e.symm ⟨(z₁, z₂), hmg⟩
    have hspec := he z
    rw [e.apply_symm_apply] at hspec
    dsimp only at hspec
    obtain ⟨hperm, hs1, hs2, hfoot_u, _⟩ := hspec
    have hfootS : Fibre.footprint L₀ z.1.1.2 ⊆ S := by
      rw [hfoot_u, hfoot1]; exact union_subset hTS (hfoot2.trans sdiff_subset)
    have hkey : Copies.key L₀ p x.P w z.1.1.2 = k :=
      (key_of_sublist_opt L₀ p x w ho2 hs1 hs2 Q_T rfl rfl).trans hkey1
    have hsig : sigOf L₀ p x w z.1.1.2 = D :=
      (sigOf_of_sublist_opt L₀ p x w ho2 hs1 hs2 Q_T rfl rfl).trans hsig1
    have hreq : cutReqClosure L₀ p x z.1.1.2 = T := by
      refine cutReqClosure_eq_of_split L₀ p x z.1.1.2 T
        ((footprint_of_forall2_sites hs1).trans hfoot1)
        ((cutPureReq_of_forall2_sites hs1).mpr hp1)
        ((isOpt_of_forall2_sites hs2).mpr ho2) ?_
      rw [footprint_of_forall2_sites hs2]
      exact disjoint_left.mpr fun s hsT hs2 => (mem_sdiff.mp (hfoot2 hs2)).2 hsT
    exact ⟨z.1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hkey, hsig, hfootS⟩, hreq⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨(z₁, z₂), hmg⟩)⟩
  · intro z hz
    have hspec := he ⟨z, hspl_of z hz⟩
    dsimp only at hspec
    obtain ⟨hperm, hs1, hs2, _, _⟩ := hspec
    have hreq : cutReqClosure L₀ p x z.1.2 = T := (mem_filter.mp hz).2
    have hprops := cutReqClosure_split_props L₀ p x z.1.2
    rw [hreq] at hprops
    have hopt2 : isOpt L₀ p x (e ⟨z, hspl_of z hz⟩).1.2.1.2 :=
      (isOpt_of_forall2_sites hs2).mp hprops.2.2.1
    exact rawExact_mul_of_perm_darts hd Q ε h p x w η a u z_v v θ hopt2 hperm hs1 hs2

open Classical in
/-- **Direct upper bound on `Connected.cost (Fibre.optional) (Fibre.restrict D k) δ`**
over purely-required placed configurations `CutPlacedReq(D, k)`. -/
theorem cut_cost_restrict_le_placedReq (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) {δ α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ q : D8.Dart x,
      ∑ γ ∈ (univ : Finset (CutOptComp hd Q ε h p x w)).filter (fun γ => q ∈ cutOptQ hd Q ε h p x w γ),
        ‖cutOptW hd Q ε h p x w η a u z_v v θ γ‖ *
          Real.exp (δ * ((cutOptF hd Q ε h p x w γ).card : ℝ)) *
          (1 + α) ^ (cutOptQ hd Q ε h p x w γ).card ≤ α) :
    Connected.cost (Fibre.optional hd Q ε h p x w η a u z_v v θ)
        (Fibre.restrict hd Q ε h p x w η a u z_v v θ D k) δ ≤
      ∑ r ∈ (univ : Finset (CutPlacedReq hd Q ε h p x w)).filter
          (fun r => sigOf L₀ p x w r.1.1.2 = D ∧ Copies.key L₀ p x.P w r.1.1.2 = k),
        ‖rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2‖ *
          Real.exp (δ * ((Fibre.footprint L₀ r.1.1.2).card : ℝ)) *
          (1 + α) ^ (matDarts x r.1.1.2).card := by
  have hfun : Fibre.optional hd Q ε h p x w η a u z_v v θ =
      (cutOptGas hd Q ε h p x w η a u z_v v θ).Z :=
    funext fun S => cut_optional_eq_mkDartGas hd Q ε h p x w η a u z_v v θ hx hw S
  rw [hfun]
  exact DartHardCore.cost_le_dartHardCore (cutOptGas hd Q ε h p x w η a u z_v v θ)
    (cut_restrict_dartHardCore hd Q ε h p x w η a u z_v v θ hx hw D k) hα0 hα

end RestrictCut

end CritFPTAS.CA1V2J.P16.altAgy
end
