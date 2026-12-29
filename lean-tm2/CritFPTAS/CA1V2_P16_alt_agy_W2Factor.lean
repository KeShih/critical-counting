import CritFPTAS.CA1V2_P16_alt_agy_W2Split
import CritFPTAS.CA1V2_P16_alt_agy_DartHardCore
import CritFPTAS.CA1V2_P16_core

/-!
# CA-1 v2, P16 (`altAgy`). `(W2)` Exact `DartHardCore` Gas and Required-Sum Factorization

Builds on `W2Split.placed_split_equiv` and `DartHardCore` to establish:

1. **Site-reachability and connected components** (`reachSites`, `SitesConnected`, `PureReq`):
   deterministic finite closure on `Fin (x.t + 1)` decomposing any placement into its
   `Fibre.sites`-connected components.
2. **Exact `mkDartGas` representation of `Fibre.optional`** (`optional_avoid_eq_dartPartSum`,
   `optional_eq_mkDartGas`, `optional_exponent_le`):
   proves by strong induction on `S.card` that `Fibre.optional S = (optGas ...).Z S` identically,
   yielding `Connected.exponent (Fibre.optional ...) δ ≤ ...` via `DartHardCore.mkDartGas_exponent_le`.
3. **Exact `DartHardCoreForm` representation of `Fibre.restrict`** (`restrict_dartHardCore`,
   `cost_restrict_le_placedReq`):
   splits every placement in `Fibre.restrict D k S` into `(z_req : PlacedReq, z_opt)` via `Q_T`,
   yielding `DartHardCoreForm` over `PlacedReq(D, k)` relative to `optGas` and bounding
   `Connected.cost (Fibre.optional) (Fibre.restrict D k) δ` by the weighted absolute sum over
   purely-required placements `PlacedReq(D, k)`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy.W2

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P16
open P21.Path P21.Slice P21.Transport P21.Occurrence
open CritFPTAS.CA1V2J.P16.altAgy

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Site-reachability closure, connected components, and `Fibre.optional = mkDartGas` -/

section ReachAndOptional
variable {d m : ℕ}

/-- One step of site-reachability expansion along overlapping `Fibre.sites` in `c`. -/
def reachStep {t : ℕ} (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1))) :
    Finset (Fin (t + 1)) :=
  S ∪ (c.filter fun I => !decide (Disjoint (Fibre.sites L I) S)).foldr
    (fun I acc => Fibre.sites L I ∪ acc) ∅

/-- Finite site-reachability closure of `S` in `c` (`t + 1` iterations suffice on `Fin (t + 1)`). -/
def reachSites {t : ℕ} (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1))) :
    Finset (Fin (t + 1)) :=
  (reachStep L c)^[t + 1] S

lemma subset_reachStep {t : ℕ} (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1))) :
    S ⊆ reachStep L c S := subset_union_left

lemma mem_foldr_union_iff {α β : Type*} [DecidableEq β] (f : α → Finset β) (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons a l ih => simp [mem_union, ih]

lemma mem_reachStep_iff {t : ℕ} (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1)))
    (s : Fin (t + 1)) :
    s ∈ reachStep L c S ↔ s ∈ S ∨ ∃ I ∈ c, ¬ Disjoint (Fibre.sites L I) S ∧ s ∈ Fibre.sites L I := by
  unfold reachStep
  rw [mem_union, mem_foldr_union_iff]
  simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  tauto

lemma reachStep_mono {t : ℕ} (L : Plan d) (c : List (Part d t)) {S₁ S₂ : Finset (Fin (t + 1))}
    (h : S₁ ⊆ S₂) : reachStep L c S₁ ⊆ reachStep L c S₂ := by
  intro s hs
  rw [mem_reachStep_iff] at hs ⊢
  rcases hs with hs | ⟨I, hI, hnd, hsI⟩
  · exact Or.inl (h hs)
  · exact Or.inr ⟨I, hI, fun hdj => hnd (hdj.mono_right h), hsI⟩

lemma reachStep_subset_of_list {t : ℕ} (L : Plan d) {c₁ c₂ : List (Part d t)}
    (hsub : ∀ I ∈ c₁, I ∈ c₂) (S : Finset (Fin (t + 1))) :
    reachStep L c₁ S ⊆ reachStep L c₂ S := by
  intro s hs
  rw [mem_reachStep_iff] at hs ⊢
  rcases hs with hs | ⟨I, hI, hnd, hsI⟩
  · exact Or.inl hs
  · exact Or.inr ⟨I, hsub I hI, hnd, hsI⟩

lemma subset_reachStep_iter {t : ℕ} (L : Plan d) (c : List (Part d t))
    (S : Finset (Fin (t + 1))) : ∀ n : ℕ, S ⊆ (reachStep L c)^[n] S
  | 0 => Subset.rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (subset_reachStep_iter L c S n).trans (subset_reachStep L c _)

lemma subset_reachSites {t : ℕ} (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1))) :
    S ⊆ reachSites L c S := subset_reachStep_iter L c S (t + 1)

lemma reachStep_iter_mono_set {t : ℕ} (L : Plan d) (c : List (Part d t))
    {S₁ S₂ : Finset (Fin (t + 1))} (h : S₁ ⊆ S₂) :
    ∀ n : ℕ, (reachStep L c)^[n] S₁ ⊆ (reachStep L c)^[n] S₂
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact reachStep_mono L c (reachStep_iter_mono_set L c h n)

lemma reachSites_mono_set {t : ℕ} (L : Plan d) (c : List (Part d t)) {S₁ S₂ : Finset (Fin (t + 1))}
    (h : S₁ ⊆ S₂) : reachSites L c S₁ ⊆ reachSites L c S₂ :=
  reachStep_iter_mono_set L c h (t + 1)

lemma reachStep_iter_mono_list {t : ℕ} (L : Plan d) {c₁ c₂ : List (Part d t)}
    (hsub : ∀ I ∈ c₁, I ∈ c₂) (S : Finset (Fin (t + 1))) :
    ∀ n : ℕ, (reachStep L c₁)^[n] S ⊆ (reachStep L c₂)^[n] S
  | 0 => Subset.rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (reachStep_mono L c₁ (reachStep_iter_mono_list L hsub S n)).trans
      (reachStep_subset_of_list L hsub _)

lemma reachSites_mono_list {t : ℕ} (L : Plan d) {c₁ c₂ : List (Part d t)}
    (hsub : ∀ I ∈ c₁, I ∈ c₂) (S : Finset (Fin (t + 1))) :
    reachSites L c₁ S ⊆ reachSites L c₂ S :=
  reachStep_iter_mono_list L hsub S (t + 1)

lemma reachSites_idem {t : ℕ} (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1))) :
    reachStep L c (reachSites L c S) = reachSites L c S := by
  let f := reachStep L c
  have hmono : ∀ n, f^[n] S ⊆ f^[n + 1] S := fun n => by
    rw [Function.iterate_succ_apply']; exact subset_reachStep L c _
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
      unfold reachSites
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

lemma reachSites_splits {t : ℕ} (L : Plan d) (c : List (Part d t)) (S : Finset (Fin (t + 1)))
    {I : Part d t} (hI : I ∈ c) :
    Fibre.sites L I ⊆ reachSites L c S ∨ Disjoint (Fibre.sites L I) (reachSites L c S) := by
  by_cases hdj : Disjoint (Fibre.sites L I) (reachSites L c S)
  · exact Or.inr hdj
  · left
    intro s hs
    rw [← reachSites_idem L c S, mem_reachStep_iff]
    exact Or.inr ⟨I, hI, hdj, hs⟩

lemma reachStep_iter_subset_of_closed {t : ℕ} (L : Plan d) (c : List (Part d t))
    {S T : Finset (Fin (t + 1))} (hST : S ⊆ T)
    (hcl : ∀ I ∈ c, ¬ Disjoint (Fibre.sites L I) T → Fibre.sites L I ⊆ T) :
    ∀ n : ℕ, (reachStep L c)^[n] S ⊆ T
  | 0 => hST
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := reachStep_iter_subset_of_closed L c hST hcl n
    intro s hs
    rw [mem_reachStep_iff] at hs
    rcases hs with hs | ⟨I, hI, hnd, hsI⟩
    · exact ih hs
    · exact hcl I hI (fun hdj => hnd (hdj.mono_right ih)) hsI

lemma reachSites_subset_of_closed {t : ℕ} (L : Plan d) (c : List (Part d t))
    {S T : Finset (Fin (t + 1))} (hST : S ⊆ T)
    (hcl : ∀ I ∈ c, ¬ Disjoint (Fibre.sites L I) T → Fibre.sites L I ⊆ T) :
    reachSites L c S ⊆ T :=
  reachStep_iter_subset_of_closed L c hST hcl (t + 1)

lemma reachSites_of_forall2_sites {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (altAgy.PartEquiv L p x w) c₁ c₂)
    (S : Finset (Fin (x.t + 1))) :
    reachSites L c₁ S = reachSites L c₂ S := by
  have hstep : ∀ U, reachStep L c₁ U = reachStep L c₂ U := by
    intro U
    ext s
    rw [mem_reachStep_iff, mem_reachStep_iff]
    refine or_congr Iff.rfl ⟨fun ⟨I, hI, hnd, hsI⟩ => ?_, fun ⟨J, hJ, hnd, hsJ⟩ => ?_⟩
    · obtain ⟨J, hJ, hIJ⟩ := forall2_mem_left h hI
      have hs : Fibre.sites L I = Fibre.sites L J := by simp [Fibre.sites, hIJ.recd]
      exact ⟨J, hJ, hs ▸ hnd, hs ▸ hsI⟩
    · obtain ⟨I, hI, hIJ⟩ := forall2_mem_right h hJ
      have hs : Fibre.sites L I = Fibre.sites L J := by simp [Fibre.sites, hIJ.recd]
      exact ⟨I, hI, hs.symm ▸ hnd, hs.symm ▸ hsJ⟩
  have hiter : ∀ n : ℕ, (reachStep L c₁)^[n] S = (reachStep L c₂)^[n] S := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]
  exact hiter (x.t + 1)

/-- A placement `c` is `Fibre.sites`-connected if it is nonempty and admits no nontrivial
`Fibre.footprint`-disjoint bipartition. -/
def SitesConnected {t : ℕ} (L : Plan d) (c : List (Part d t)) : Prop :=
  c ≠ [] ∧ ∀ Q : Part d t → Bool,
    Disjoint (Fibre.footprint L (c.filter Q)) (Fibre.footprint L (c.filter fun I => !Q I)) →
    c.filter Q = [] ∨ c.filter (fun I => !Q I) = []

lemma sitesConnected_of_forall2_sites {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (altAgy.PartEquiv L p x w) c₁ c₂) :
    SitesConnected L c₁ ↔ SitesConnected L c₂ := by
  have haux : ∀ {a b : List (Part d x.t)}, List.Forall₂ (altAgy.PartEquiv L p x w) a b →
      SitesConnected L a → SitesConnected L b := by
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

lemma reachSites_component_connected {t : ℕ} (L : Plan d) (c : List (Part d t))
    (i₀ : Fin (t + 1)) (hi₀ : i₀ ∈ Fibre.footprint L c) :
    let T := reachSites L c {i₀}
    let Q_T : Part d t → Bool := fun I => decide (Fibre.sites L I ⊆ T)
    Fibre.footprint L (c.filter Q_T) = T ∧ SitesConnected L (c.filter Q_T) := by
  dsimp only
  set T := reachSites L c {i₀}
  set Q_T : Part d t → Bool := fun I => decide (Fibre.sites L I ⊆ T)
  have hsub_T : Fibre.footprint L (c.filter Q_T) ⊆ T := by
    rw [footprint_subset_iff]
    intro I hI
    exact of_decide_eq_true (List.mem_filter.mp hI).2
  have hT_sub : T ⊆ Fibre.footprint L (c.filter Q_T) := by
    refine reachSites_subset_of_closed L c ?_ ?_
    · intro s hs
      rw [mem_singleton.mp hs]
      obtain ⟨I, hI, hiI⟩ := (mem_footprint_iff L c i₀).mp hi₀
      have hIT : Fibre.sites L I ⊆ T := by
        rcases reachSites_splits L c {i₀} hI with h | hdj
        · exact h
        · exfalso
          exact disjoint_left.mp hdj hiI (subset_reachSites L c {i₀} (mem_singleton_self i₀))
      exact (mem_footprint_iff L _ i₀).mpr ⟨I, List.mem_filter.mpr ⟨hI, decide_eq_true hIT⟩, hiI⟩
    · intro I hI hnd
      have hIT : Fibre.sites L I ⊆ T := by
        rcases reachSites_splits L c {i₀} hI with h | hdj
        · exact h
        · exact (hnd (hdj.mono_right hsub_T)).elim
      intro s hs
      exact (mem_footprint_iff L _ s).mpr ⟨I, List.mem_filter.mpr ⟨hI, decide_eq_true hIT⟩, hs⟩
  have hfoot_eq : Fibre.footprint L (c.filter Q_T) = T := Subset.antisymm hsub_T hT_sub
  refine ⟨hfoot_eq, ?_, ?_⟩
  · intro hnil
    have h0 : i₀ ∈ T := subset_reachSites L c {i₀} (mem_singleton_self i₀)
    rw [← hfoot_eq, hnil, footprint_nil] at h0
    exact notMem_empty i₀ h0
  · intro P hdj
    by_cases hi1 : i₀ ∈ Fibre.footprint L ((c.filter Q_T).filter P)
    · right
      have hT_sub1 : T ⊆ Fibre.footprint L ((c.filter Q_T).filter P) := by
        refine reachSites_subset_of_closed L c (singleton_subset_iff.mpr hi1) fun I hI hnd => ?_
        have hI1 : I ∈ c.filter Q_T := by
          refine List.mem_filter.mpr ⟨hI, decide_eq_true ?_⟩
          rcases reachSites_splits L c {i₀} hI with h | hdjT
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
          hfoot_eq ▸ subset_reachSites L c {i₀} (mem_singleton_self i₀)
        obtain ⟨I, hI, hiI⟩ := (mem_footprint_iff L _ i₀).mp hiT
        cases hPI : P I with
        | true =>
          exact (hi1 ((mem_footprint_iff L _ i₀).mpr ⟨I, List.mem_filter.mpr ⟨hI, hPI⟩, hiI⟩)).elim
        | false =>
          exact (mem_footprint_iff L _ i₀).mpr ⟨I, List.mem_filter.mpr ⟨hI, by simp [hPI]⟩, hiI⟩
      have hT_sub2 : T ⊆ Fibre.footprint L ((c.filter Q_T).filter fun J => !P J) := by
        refine reachSites_subset_of_closed L c (singleton_subset_iff.mpr hi2) fun I hI hnd => ?_
        have hI1 : I ∈ c.filter Q_T := by
          refine List.mem_filter.mpr ⟨hI, decide_eq_true ?_⟩
          rcases reachSites_splits L c {i₀} hI with h | hdjT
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

lemma reachSites_eq_of_connected_split {t : ℕ} (L : Plan d) (c : List (Part d t))
    (T : Finset (Fin (t + 1))) (i₀ : Fin (t + 1)) (hi₀ : i₀ ∈ T)
    (hfoot1 : Fibre.footprint L (c.filter fun I => decide (Fibre.sites L I ⊆ T)) = T)
    (hconn1 : SitesConnected L (c.filter fun I => decide (Fibre.sites L I ⊆ T)))
    (hdj : Disjoint T (Fibre.footprint L (c.filter fun I => !decide (Fibre.sites L I ⊆ T)))) :
    reachSites L c {i₀} = T := by
  let Q_T : Part d t → Bool := fun I => decide (Fibre.sites L I ⊆ T)
  have hsub : reachSites L c {i₀} ⊆ T := by
    refine reachSites_subset_of_closed L c (singleton_subset_iff.mpr hi₀) fun I hI hnd => ?_
    by_cases hIT : Fibre.sites L I ⊆ T
    · exact hIT
    · exfalso
      have hI2 : I ∈ c.filter (fun J => !Q_T J) :=
        List.mem_filter.mpr ⟨hI, by simp [Q_T, hIT]⟩
      apply hnd
      refine disjoint_left.mpr fun s hsI hsT => disjoint_left.mp hdj hsT ?_
      exact (mem_footprint_iff L _ s).mpr ⟨I, hI2, hsI⟩
  refine Subset.antisymm hsub ?_
  set Sstar := reachSites L c {i₀}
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
    rcases reachSites_splits L c {i₀} (List.mem_filter.mp (List.mem_filter.mp hI₂).1).1 with h | hdjS
    · exact h2 h
    · exact disjoint_left.mp hdjS hsI₂ (h1 hsI₁)
  have h1_ne : (c.filter Q_T).filter P_S ≠ [] := by
    have hi1 : i₀ ∈ Fibre.footprint L (c.filter Q_T) := hfoot1 ▸ hi₀
    obtain ⟨I, hI, hiI⟩ := (mem_footprint_iff L _ i₀).mp hi1
    have hIS : Fibre.sites L I ⊆ Sstar := by
      rcases reachSites_splits L c {i₀} (List.mem_filter.mp hI).1 with h | hdjS
      · exact h
      · exact (disjoint_left.mp hdjS hiI (subset_reachSites L c {i₀} (mem_singleton_self i₀))).elim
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

/-! ### General-`B` site-erasure identity for `DartHardCore.dartPartSum` -/

lemma dartPartSum_union_eq_filter {ι D Ω : Type} [DecidableEq ι] [DecidableEq D] [DecidableEq Ω]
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

lemma dartPartSum_erase_site_avoid {ι D Ω : Type} [DecidableEq ι] [DecidableEq D] [DecidableEq Ω]
    (s : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D) (w : Ω → ℂ)
    (B : Finset D) (i : ι) (S : Finset ι) :
    DartHardCore.dartPartSum s F Q w B S - DartHardCore.dartPartSum s F Q w B (S.erase i) =
      ∑ γ ∈ s.filter (fun γ => i ∈ F γ ∧ F γ ⊆ S ∧ Disjoint (Q γ) B),
        w γ * DartHardCore.dartPartSum s F Q w (B ∪ Q γ) (S \ F γ) := by
  let sB := s.filter fun γ => Disjoint (Q γ) B
  have h1 : DartHardCore.dartPartSum s F Q w B S = DartHardCore.dartPartSum sB F Q w ∅ S := by
    simpa only [union_empty] using dartPartSum_union_eq_filter s F Q w B ∅ S
  have h2 : DartHardCore.dartPartSum s F Q w B (S.erase i) =
      DartHardCore.dartPartSum sB F Q w ∅ (S.erase i) := by
    simpa only [union_empty] using dartPartSum_union_eq_filter s F Q w B ∅ (S.erase i)
  rw [h1, h2, DartHardCore.dartPartSum_erase_site sB F Q w i S]
  refine sum_congr ?_ fun γ _ => ?_
  · ext γ; simp only [sB, mem_filter]; tauto
  · rw [dartPartSum_union_eq_filter]

/-! ### Exact `mkDartGas` representation of `Fibre.optional` -/

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z_v v : ℂ) (θ : Fin x.t → Fin m)

local notation "L₀" => (plan hd Q ε h)

/-- Single `Fibre.sites`-connected optional placed configurations. -/
abbrev OptComp :=
  { z : Placed hd Q ε h p x w // isOpt L₀ p x z.1.2 ∧ SitesConnected L₀ z.1.2 }

open Classical in
noncomputable instance optCompFintype : Fintype (OptComp hd Q ε h p x w) :=
  Subtype.fintype _

/-- Footprint of a connected optional component in `Fin (x.t + 1)`. -/
def optF (γ : OptComp hd Q ε h p x w) : Finset (Fin (x.t + 1)) :=
  Fibre.footprint L₀ γ.1.1.2

lemma optF_nonempty (γ : OptComp hd Q ε h p x w) : (optF hd Q ε h p x w γ).Nonempty :=
  (footprint_nonempty_iff L₀ γ.1.1.2).mpr γ.2.2.1

/-- Matrix output dart set of a connected optional component. -/
def optQ (γ : OptComp hd Q ε h p x w) : Finset (D8.Dart x) :=
  matDarts x γ.1.1.2

/-- Exact complex weight of a connected optional component. -/
def optW (γ : OptComp hd Q ε h p x w) : ℂ :=
  rawExact hd Q ε h p x w η a u z_v v θ γ.1.1.2

open Classical in
/-- Canonical `DartHardCore.DartGas` built from single connected optional components. -/
def optGas : DartHardCore.DartGas (Fin (x.t + 1)) (D8.Dart x) (OptComp hd Q ε h p x w) :=
  DartHardCore.mkDartGas (univ : Finset (OptComp hd Q ε h p x w))
    (optF hd Q ε h p x w) (fun γ _ => optF_nonempty hd Q ε h p x w γ)
    (optQ hd Q ε h p x w) (optW hd Q ε h p x w η a u z_v v θ)

lemma optGas_Z_eq (S : Finset (Fin (x.t + 1))) :
    (optGas hd Q ε h p x w η a u z_v v θ).Z S =
      (optGas hd Q ε h p x w η a u z_v v θ).Zavoid ∅ S :=
  ((optGas hd Q ε h p x w η a u z_v v θ).hZavoid_empty S).symm

open Classical in
lemma optGas_Zavoid_empty (B : Finset (D8.Dart x)) :
    (optGas hd Q ε h p x w η a u z_v v θ).Zavoid B ∅ = 1 := by
  unfold optGas DartHardCore.mkDartGas
  dsimp only
  exact DartHardCore.dartPartSum_empty (univ : Finset (OptComp hd Q ε h p x w))
    (optF hd Q ε h p x w) (fun γ _ => optF_nonempty hd Q ε h p x w γ)
    (optQ hd Q ε h p x w) (optW hd Q ε h p x w η a u z_v v θ) B

open Classical in
lemma optGas_Zavoid_erase (B : Finset (D8.Dart x)) (i : Fin (x.t + 1)) (S : Finset (Fin (x.t + 1))) :
    (optGas hd Q ε h p x w η a u z_v v θ).Zavoid B S -
        (optGas hd Q ε h p x w η a u z_v v θ).Zavoid B (S.erase i) =
      ∑ γ ∈ (univ : Finset (OptComp hd Q ε h p x w)).filter
          (fun γ => i ∈ optF hd Q ε h p x w γ ∧ optF hd Q ε h p x w γ ⊆ S ∧
            Disjoint (optQ hd Q ε h p x w γ) B),
        optW hd Q ε h p x w η a u z_v v θ γ *
          (optGas hd Q ε h p x w η a u z_v v θ).Zavoid (B ∪ optQ hd Q ε h p x w γ)
            (S \ optF hd Q ε h p x w γ) := by
  unfold optGas DartHardCore.mkDartGas
  dsimp only
  exact dartPartSum_erase_site_avoid (univ : Finset (OptComp hd Q ε h p x w))
    (optF hd Q ε h p x w) (optQ hd Q ε h p x w) (optW hd Q ε h p x w η a u z_v v θ) B i S

open Classical in
/-- Exact dart-avoiding optional sum equality: for EVERY site set `S` and forbidden dart set `B`,
summing `rawExact` over `isOpt` placed configurations inside `S` avoiding `B` equals
`(optGas ...).Zavoid B S`. -/
theorem optional_avoid_eq_dartPartSum (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (S : Finset (Fin (x.t + 1))) (B : Finset (D8.Dart x)) :
    (∑ z ∈ (univ : Finset (Placed hd Q ε h p x w)).filter
        (fun z => isOpt L₀ p x z.1.2 ∧ Fibre.footprint L₀ z.1.2 ⊆ S ∧ Disjoint (matDarts x z.1.2) B),
      rawExact hd Q ε h p x w η a u z_v v θ z.1.2) =
      (optGas hd Q ε h p x w η a u z_v v θ).Zavoid B S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S B with
  | ind k ih =>
    by_cases hSe : S = ∅
    · subst hSe
      rw [optGas_Zavoid_empty]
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
        have hfoot := (mem_filter.mp hz).2.2.1
        exact hne (hz0_uniq z ((Fibre.foot_empty L₀ z.1.2).mp hfoot))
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
          (optGas hd Q ε h p x w η a u z_v v θ).Zavoid B (S.erase i₀) := by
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
      have hmaps : ∀ z ∈ Hit, reachSites L₀ z.1.2 {i₀} ∈ Ts := by
        intro z hz
        obtain ⟨hAll, hi_z⟩ := mem_filter.mp hz
        have hfootS := (mem_filter.mp hAll).2.2.1
        refine mem_filter.mpr ⟨mem_powerset.mpr ?_, subset_reachSites L₀ z.1.2 {i₀} (mem_singleton_self i₀)⟩
        refine reachSites_subset_of_closed L₀ z.1.2 (singleton_subset_iff.mpr hi₀) fun I hI _ => ?_
        exact (footprint_subset_iff L₀ z.1.2 S).mp hfootS I hI
      have hpart2 : ∑ z ∈ Hit, rawExact hd Q ε h p x w η a u z_v v θ z.1.2 =
          ∑ γ ∈ (univ : Finset (OptComp hd Q ε h p x w)).filter
              (fun γ => i₀ ∈ optF hd Q ε h p x w γ ∧ optF hd Q ε h p x w γ ⊆ S ∧
                Disjoint (optQ hd Q ε h p x w γ) B),
            optW hd Q ε h p x w η a u z_v v θ γ *
              (optGas hd Q ε h p x w η a u z_v v θ).Zavoid (B ∪ optQ hd Q ε h p x w γ)
                (S \ optF hd Q ε h p x w γ) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        have hmapsR : ∀ γ ∈ (univ : Finset (OptComp hd Q ε h p x w)).filter
            (fun γ => i₀ ∈ optF hd Q ε h p x w γ ∧ optF hd Q ε h p x w γ ⊆ S ∧
              Disjoint (optQ hd Q ε h p x w γ) B),
            optF hd Q ε h p x w γ ∈ Ts := by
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
        set O₁ : Finset (Placed hd Q ε h p x w) := (univ : Finset (Placed hd Q ε h p x w)).filter
          (fun z₁ => isOpt L₀ p x z₁.1.2 ∧ SitesConnected L₀ z₁.1.2 ∧
            Fibre.footprint L₀ z₁.1.2 = T ∧ Disjoint (matDarts x z₁.1.2) B)
        set O₂ : Finset (Placed hd Q ε h p x w) := (univ : Finset (Placed hd Q ε h p x w)).filter
          (fun z₂ => isOpt L₀ p x z₂.1.2 ∧ Fibre.footprint L₀ z₂.1.2 ⊆ S \ T ∧
            Disjoint (matDarts x z₂.1.2) B)
        have hrhs_T :
            (∑ γ ∈ ((univ : Finset (OptComp hd Q ε h p x w)).filter
                (fun γ => i₀ ∈ optF hd Q ε h p x w γ ∧ optF hd Q ε h p x w γ ⊆ S ∧
                  Disjoint (optQ hd Q ε h p x w γ) B)).filter (fun γ => optF hd Q ε h p x w γ = T),
              optW hd Q ε h p x w η a u z_v v θ γ *
                (optGas hd Q ε h p x w η a u z_v v θ).Zavoid (B ∪ optQ hd Q ε h p x w γ)
                  (S \ optF hd Q ε h p x w γ)) =
            ∑ pr ∈ O₁ ×ˢ O₂,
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
            have hFT : optF hd Q ε h p x w γ = T := (mem_filter.mp hγ).2
            rw [hFT, ← ih (S \ T).card hcard_sdiff (S \ T) (B ∪ optQ hd Q ε h p x w γ) rfl,
              Finset.mul_sum, ← Finset.sum_filter]
            refine sum_congr ?_ fun z₂ _ => rfl
            ext z₂
            simp only [O₂, mem_filter, mem_univ, true_and, optQ, disjoint_union_right]
            exact ⟨fun ⟨ho, hf, hB, hQ⟩ => ⟨⟨ho, hf, hB⟩, hQ.symm⟩,
              fun ⟨⟨ho, hf, hB⟩, hQ⟩ => ⟨ho, hf, hB, hQ.symm⟩⟩
        rw [hrhs_T]
        have hspl_of : ∀ z ∈ Hit.filter (fun z => reachSites L₀ z.1.2 {i₀} = T),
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
            rcases reachSites_splits L₀ z.1.2 {i₀} (List.mem_filter.mp hI₂).1 with h | hdj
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
          have hrc := reachSites_component_connected L₀ z.1.2 i₀ hi_z
          rw [hreq] at hrc
          have hfoot1 : Fibre.footprint L₀ (e ⟨z, hspl_of z hz⟩).1.1.1.2 = T := by
            rw [← footprint_of_forall2_sites hs1]; exact hrc.1
          have hconn1 : SitesConnected L₀ (e ⟨z, hspl_of z hz⟩).1.1.1.2 :=
            (sitesConnected_of_forall2_sites hs1).mp hrc.2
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
          have hm1 : (e ⟨z, hspl_of z hz⟩).1.1 ∈ O₁ :=
            mem_filter.mpr ⟨mem_univ _, hopt1, hconn1, hfoot1, hdjB.1⟩
          have hm2 : (e ⟨z, hspl_of z hz⟩).1.2 ∈ O₂ :=
            mem_filter.mpr ⟨mem_univ _, hopt2, hfoot2, hdjB.2⟩
          exact mem_product.mpr ⟨hm1, hm2⟩
        · intro z₁ hz₁ z₂ hz₂ heq
          have heq' : e ⟨z₁, hspl_of z₁ hz₁⟩ = e ⟨z₂, hspl_of z₂ hz₂⟩ := Subtype.ext heq
          exact congrArg Subtype.val (e.injective heq')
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
          have hreq : reachSites L₀ z.1.1.2 {i₀} = T := by
            refine reachSites_eq_of_connected_split L₀ z.1.1.2 T i₀ hiT
              ((footprint_of_forall2_sites hs1).trans hfoot1)
              ((sitesConnected_of_forall2_sites hs1).mpr hc1) ?_
            rw [footprint_of_forall2_sites hs2]
            exact disjoint_left.mpr fun s hsT hs2 => (mem_sdiff.mp (hfoot2 hs2)).2 hsT
          have hz_mem : z.1 ∈ Hit.filter (fun z => reachSites L₀ z.1.2 {i₀} = T) :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hopt_z, hfootS, hdjB⟩, hi_z⟩, hreq⟩
          exact ⟨z.1, hz_mem, congrArg Subtype.val (e.apply_symm_apply ⟨(z₁, z₂), hmg⟩)⟩
        · intro z hz
          have hspec := he ⟨z, hspl_of z hz⟩
          dsimp only at hspec
          obtain ⟨hperm, hs1, hs2, _, _⟩ := hspec
          have hopt_z := (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2.1
          have hopt2 : isOpt L₀ p x (e ⟨z, hspl_of z hz⟩).1.2.1.2 :=
            (isOpt_of_forall2_sites hs2).mp fun I hI => hopt_z I (List.mem_filter.mp hI).1
          exact rawExact_mul_of_perm_darts hd Q ε h p x w η a u z_v v θ hopt2 hperm hs1 hs2
      rw [hsplit_all, hpart1, hpart2,
        ← optGas_Zavoid_erase hd Q ε h p x w η a u z_v v θ B i₀ S]
      ring

open Classical in
/-- **Exact `mkDartGas` representation of `Fibre.optional`**:
for every site set `S ⊆ Fin (x.t + 1)`, `Fibre.optional S = (optGas ...).Z S`. -/
theorem optional_eq_mkDartGas (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (S : Finset (Fin (x.t + 1))) :
    Fibre.optional hd Q ε h p x w η a u z_v v θ S =
      (optGas hd Q ε h p x w η a u z_v v θ).Z S := by
  rw [optional_eq_isOpt hd Q ε h p x w η a u z_v v θ hx hw S]
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨ePl, hePl⟩ := Occurrence.placements L₀ p x w hr hg
  rw [optGas_Z_eq, ← optional_avoid_eq_dartPartSum hd Q ε h p x w η a u z_v v θ hx hw S ∅]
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
/-- **`Connected.exponent` upper bound for `Fibre.optional` from `(W2)` + `DartHardCore`**:
bounds the optional cluster-expansion exponent by the signed single-component sum, the dart
collision discrepancy, and the B20 square load on `Fin (x.t + 1)`. -/
theorem optional_exponent_le (hx : OK (L₀).K ε p x) (hw : x.P.live w) {δ α : ℝ}
    (hδ : 0 < δ) (hα0 : 0 ≤ α)
    (hα : ∀ q : D8.Dart x,
      ∑ γ ∈ (univ : Finset (OptComp hd Q ε h p x w)).filter (fun γ => q ∈ optQ hd Q ε h p x w γ),
        ‖optW hd Q ε h p x w η a u z_v v θ γ‖ *
          Real.exp (δ * ((optF hd Q ε h p x w γ).card : ℝ)) *
          (1 + α) ^ (optQ hd Q ε h p x w γ).card ≤ α) :
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z_v v θ) δ ≤
      (∑ γ : OptComp hd Q ε h p x w, optW hd Q ε h p x w η a u z_v v θ γ).re +
      (∑ γ : OptComp hd Q ε h p x w,
        ‖optW hd Q ε h p x w η a u z_v v θ γ‖ *
          Real.exp (δ * ((optF hd Q ε h p x w γ).card : ℝ)) *
          ((1 + α) ^ (optQ hd Q ε h p x w γ).card - 1)) +
      SCCube.b20C δ * ∑ i : Fin (x.t + 1),
        (∑ γ ∈ (univ : Finset (OptComp hd Q ε h p x w)).filter (fun γ => i ∈ optF hd Q ε h p x w γ),
          ‖optW hd Q ε h p x w η a u z_v v θ γ‖ *
            Real.exp (δ * ((optF hd Q ε h p x w γ).card : ℝ)) *
            (1 + α) ^ (optQ hd Q ε h p x w γ).card) ^ 2 := by
  have hfun : Fibre.optional hd Q ε h p x w η a u z_v v θ =
      (optGas hd Q ε h p x w η a u z_v v θ).Z :=
    funext fun S => optional_eq_mkDartGas hd Q ε h p x w η a u z_v v θ hx hw S
  rw [hfun]
  unfold optGas
  exact DartHardCore.mkDartGas_exponent_le (univ : Finset (OptComp hd Q ε h p x w))
    (optF hd Q ε h p x w) (fun γ _ => optF_nonempty hd Q ε h p x w γ)
    (optQ hd Q ε h p x w) (optW hd Q ε h p x w η a u z_v v θ) hδ hα0 hα

end ReachAndOptional

/-! ## 2. Exact `DartHardCoreForm` for `Fibre.restrict` over purely-required placements -/

section RestrictFactor
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z_v v : ℂ) (θ : Fin x.t → Fin m)

local notation "L₀" => (plan hd Q ε h)

/-- Union of `Fibre.sites` over all non-optional (required-seed) parts of `c`. -/
def nonOptSites (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) :
    Finset (Fin (x.t + 1)) := by
  classical
  exact Fibre.footprint L (c.filter fun I => !decide (isOptPart L p x I))

/-- Required-component footprint closure of `c`. -/
def reqClosure (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) :
    Finset (Fin (x.t + 1)) :=
  reachSites L c (nonOptSites L p x c)

/-- A placement `c` is purely required if every part belongs to a `Fibre.sites`-connected component
containing at least one non-optional part (equivalently `Fibre.footprint L c ⊆ reqClosure c`). -/
def PureReq (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) : Prop :=
  Fibre.footprint L c ⊆ reqClosure L p x c

lemma nonOptSites_subset_footprint (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) :
    nonOptSites L p x c ⊆ Fibre.footprint L c := by
  classical
  intro s hs
  obtain ⟨I, hI, hsI⟩ := (mem_footprint_iff L _ s).mp hs
  exact (mem_footprint_iff L c s).mpr ⟨I, (List.mem_filter.mp hI).1, hsI⟩

lemma reqClosure_subset_footprint (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) :
    reqClosure L p x c ⊆ Fibre.footprint L c :=
  reachSites_subset_of_closed L c (nonOptSites_subset_footprint L p x c) fun I hI _ s hs =>
    (mem_footprint_iff L c s).mpr ⟨I, hI, hs⟩

lemma nonOptSites_of_forall2_sites {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (altAgy.PartEquiv L p x w) c₁ c₂) :
    nonOptSites L p x c₁ = nonOptSites L p x c₂ := by
  classical
  unfold nonOptSites
  refine footprint_of_forall2_sites (p := p) (w := w) ?_
  induction h with
  | nil => exact .nil
  | @cons I J _ _ hIJ _ ih =>
    have hopt : decide (isOptPart L p x I) = decide (isOptPart L p x J) := by
      simp [hIJ.isOptPart_iff]
    simp only [List.filter_cons, hopt]
    split_ifs
    · exact .cons hIJ ih
    · exact ih

lemma pureReq_of_forall2_sites {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (altAgy.PartEquiv L p x w) c₁ c₂) :
    PureReq L p x c₁ ↔ PureReq L p x c₂ := by
  unfold PureReq reqClosure
  rw [footprint_of_forall2_sites h, nonOptSites_of_forall2_sites h, reachSites_of_forall2_sites h]

lemma reqClosure_split_props (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) :
    let T := reqClosure L p x c
    let Q_T : Part d x.t → Bool := fun I => decide (Fibre.sites L I ⊆ T)
    Fibre.footprint L (c.filter Q_T) = T ∧
    PureReq L p x (c.filter Q_T) ∧
    isOpt L p x (c.filter fun I => !Q_T I) ∧
    Disjoint (Fibre.footprint L (c.filter Q_T)) (Fibre.footprint L (c.filter fun I => !Q_T I)) := by
  classical
  dsimp only
  set T := reqClosure L p x c
  set Q_T : Part d x.t → Bool := fun I => decide (Fibre.sites L I ⊆ T)
  have hsub1 : Fibre.footprint L (c.filter Q_T) ⊆ T := by
    rw [footprint_subset_iff]
    intro I hI; exact of_decide_eq_true (List.mem_filter.mp hI).2
  have hnonOpt_sub : nonOptSites L p x c ⊆ Fibre.footprint L (c.filter Q_T) := by
    intro s hs
    obtain ⟨I, hI, hsI⟩ := (mem_footprint_iff L _ s).mp hs
    have hIm := (List.mem_filter.mp hI).1
    have hIT : Fibre.sites L I ⊆ T := fun s' hs' =>
      subset_reachSites L c (nonOptSites L p x c) ((mem_footprint_iff L _ s').mpr ⟨I, hI, hs'⟩)
    exact (mem_footprint_iff L _ s).mpr ⟨I, List.mem_filter.mpr ⟨hIm, decide_eq_true hIT⟩, hsI⟩
  have hT_sub1 : T ⊆ Fibre.footprint L (c.filter Q_T) := by
    refine reachSites_subset_of_closed L c hnonOpt_sub fun I hI hnd => ?_
    have hIT : Fibre.sites L I ⊆ T := by
      rcases reachSites_splits L c (nonOptSites L p x c) hI with h | hdj
      · exact h
      · exact (hnd (hdj.mono_right hsub1)).elim
    intro s hs
    exact (mem_footprint_iff L _ s).mpr ⟨I, List.mem_filter.mpr ⟨hI, decide_eq_true hIT⟩, hs⟩
  have hfoot1 : Fibre.footprint L (c.filter Q_T) = T := Subset.antisymm hsub1 hT_sub1
  have hopt2 : isOpt L p x (c.filter fun I => !Q_T I) := by
    intro I hI
    obtain ⟨hIm, hQT⟩ := List.mem_filter.mp hI
    have hnotT : ¬ Fibre.sites L I ⊆ T := by simpa [Q_T] using hQT
    by_contra hno
    apply hnotT
    intro s hs
    exact subset_reachSites L c (nonOptSites L p x c)
      ((mem_footprint_iff L _ s).mpr ⟨I, List.mem_filter.mpr ⟨hIm, by simp [hno]⟩, hs⟩)
  have hdj : Disjoint (Fibre.footprint L (c.filter Q_T))
      (Fibre.footprint L (c.filter fun I => !Q_T I)) := by
    refine disjoint_left.mpr fun s hs1 hs2 => ?_
    obtain ⟨I₂, hI₂, hsI₂⟩ := (mem_footprint_iff L _ s).mp hs2
    obtain ⟨hIm₂, hQT₂⟩ := List.mem_filter.mp hI₂
    have hnotT : ¬ Fibre.sites L I₂ ⊆ T := by simpa [Q_T] using hQT₂
    rcases reachSites_splits L c (nonOptSites L p x c) hIm₂ with h | hdjT
    · exact hnotT h
    · have hsT : s ∈ reachSites L c (nonOptSites L p x c) := by
        change s ∈ T; rw [← hfoot1]; exact hs1
      exact disjoint_left.mp hdjT hsI₂ hsT
  have hnonOpt_eq : nonOptSites L p x (c.filter Q_T) = nonOptSites L p x c := by
    ext s
    simp only [nonOptSites, mem_footprint_iff, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨I, ⟨⟨hIm, _⟩, hno⟩, hsI⟩; exact ⟨I, ⟨hIm, hno⟩, hsI⟩
    · rintro ⟨I, ⟨hIm, hno⟩, hsI⟩
      have hIT : Fibre.sites L I ⊆ T := fun s' hs' =>
        subset_reachSites L c (nonOptSites L p x c)
          ((mem_footprint_iff L _ s').mpr ⟨I, List.mem_filter.mpr ⟨hIm, by simp [hno]⟩, hs'⟩)
      exact ⟨I, ⟨⟨hIm, decide_eq_true hIT⟩, hno⟩, hsI⟩
  have hpure1 : PureReq L p x (c.filter Q_T) := by
    unfold PureReq reqClosure
    rw [hfoot1, hnonOpt_eq]
    refine reachSites_subset_of_closed L c (subset_reachSites L (c.filter Q_T) (nonOptSites L p x c))
      fun I hI hnd => ?_
    have hsub_cl : reachSites L (c.filter Q_T) (nonOptSites L p x c) ⊆ T :=
      reachSites_mono_list L (fun J hJ => (List.mem_filter.mp hJ).1) (nonOptSites L p x c)
    have hIT : Fibre.sites L I ⊆ T := by
      rcases reachSites_splits L c (nonOptSites L p x c) hI with h | hdjT
      · exact h
      · exact (hnd (hdjT.mono_right hsub_cl)).elim
    rcases reachSites_splits L (c.filter Q_T) (nonOptSites L p x c)
        (List.mem_filter.mpr ⟨hI, decide_eq_true hIT⟩) with h | hdj'
    · exact h
    · exact (hnd hdj').elim
  exact ⟨hfoot1, hpure1, hopt2, hdj⟩

lemma reqClosure_eq_of_split (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t))
    (T : Finset (Fin (x.t + 1)))
    (hfoot1 : Fibre.footprint L (c.filter fun I => decide (Fibre.sites L I ⊆ T)) = T)
    (hpure1 : PureReq L p x (c.filter fun I => decide (Fibre.sites L I ⊆ T)))
    (hopt2 : isOpt L p x (c.filter fun I => !decide (Fibre.sites L I ⊆ T)))
    (hdj : Disjoint T (Fibre.footprint L (c.filter fun I => !decide (Fibre.sites L I ⊆ T)))) :
    reqClosure L p x c = T := by
  classical
  let Q_T : Part d x.t → Bool := fun I => decide (Fibre.sites L I ⊆ T)
  have hnonOpt_eq : nonOptSites L p x c = nonOptSites L p x (c.filter Q_T) := by
    ext s
    simp only [nonOptSites, mem_footprint_iff, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨I, ⟨hIm, hno⟩, hsI⟩
      cases hQI : Q_T I with
      | true => exact ⟨I, ⟨⟨hIm, hQI⟩, hno⟩, hsI⟩
      | false =>
        exfalso
        have hnot : ¬ Fibre.sites L I ⊆ T := of_decide_eq_false hQI
        exact hno (hopt2 I (List.mem_filter.mpr ⟨hIm, by simp [hnot]⟩))
    · rintro ⟨I, ⟨⟨hIm, _⟩, hno⟩, hsI⟩
      exact ⟨I, ⟨hIm, hno⟩, hsI⟩
  have hsub : reqClosure L p x c ⊆ T := by
    unfold reqClosure
    rw [hnonOpt_eq]
    refine reachSites_subset_of_closed L c
      ((nonOptSites_subset_footprint L p x _).trans hfoot1.le) fun I hI hnd => ?_
    by_cases hIT : Fibre.sites L I ⊆ T
    · exact hIT
    · exfalso
      have hI2 : I ∈ c.filter (fun J => !Q_T J) :=
        List.mem_filter.mpr ⟨hI, by simp [Q_T, hIT]⟩
      exact hnd (disjoint_left.mpr fun s hsI hsT =>
        disjoint_left.mp hdj hsT ((mem_footprint_iff L _ s).mpr ⟨I, hI2, hsI⟩))
  have hsup : T ⊆ reqClosure L p x c := by
    rw [← hfoot1]
    refine hpure1.trans ?_
    unfold reqClosure
    rw [hnonOpt_eq]
    exact reachSites_mono_list L (fun I hI => (List.mem_filter.mp hI).1) _
  exact Subset.antisymm hsub hsup

/-- Purely-required placed configurations (every `Fibre.sites`-connected component contains at
least one non-optional part). -/
abbrev PlacedReq := { z : Placed hd Q ε h p x w // PureReq L₀ p x z.1.2 }

open Classical in
noncomputable instance placedReqFintype : Fintype (PlacedReq hd Q ε h p x w) :=
  Subtype.fintype _

open Classical in
/-- **Exact `DartHardCoreForm` representation of `Fibre.restrict D k`** over purely-required
placed configurations `PlacedReq(D, k)` relative to `optGas`. -/
theorem restrict_dartHardCore (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    DartHardCore.DartHardCoreForm (optGas hd Q ε h p x w η a u z_v v θ)
      ((univ : Finset (PlacedReq hd Q ε h p x w)).filter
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
  have hmapsL : ∀ z ∈ All, reqClosure L₀ p x z.1.2 ∈ S.powerset := fun z hz =>
    mem_powerset.mpr ((reqClosure_subset_footprint L₀ p x z.1.2).trans (mem_filter.mp hz).2.2.2)
  have hmapsR : ∀ r ∈ ((univ : Finset (PlacedReq hd Q ε h p x w)).filter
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
  set P₁ : Finset (Placed hd Q ε h p x w) := (univ : Finset (Placed hd Q ε h p x w)).filter
    (fun z₁ => PureReq L₀ p x z₁.1.2 ∧ sigOf L₀ p x w z₁.1.2 = D ∧
      Copies.key L₀ p x.P w z₁.1.2 = k ∧ Fibre.footprint L₀ z₁.1.2 = T)
  set P₂ : Finset (Placed hd Q ε h p x w) := (univ : Finset (Placed hd Q ε h p x w)).filter
    (fun z₂ => isOpt L₀ p x z₂.1.2 ∧ Fibre.footprint L₀ z₂.1.2 ⊆ S \ T)
  have hrhs_T :
      (∑ r ∈ (((univ : Finset (PlacedReq hd Q ε h p x w)).filter
          (fun r => sigOf L₀ p x w r.1.1.2 = D ∧ Copies.key L₀ p x.P w r.1.1.2 = k)).filter
            (fun r => Fibre.footprint L₀ r.1.1.2 ⊆ S)).filter
            (fun r => Fibre.footprint L₀ r.1.1.2 = T),
        rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2 *
          (optGas hd Q ε h p x w η a u z_v v θ).Zavoid (matDarts x r.1.1.2)
            (S \ Fibre.footprint L₀ r.1.1.2)) =
      ∑ pr ∈ P₁ ×ˢ P₂,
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
      rw [hFT, ← optional_avoid_eq_dartPartSum hd Q ε h p x w η a u z_v v θ hx hw (S \ T)
        (matDarts x r.1.1.2), Finset.mul_sum, ← Finset.sum_filter]
      refine sum_congr ?_ fun z₂ _ => rfl
      ext z₂
      simp only [P₂, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨ho, hf, hdj⟩ => ⟨⟨ho, hf⟩, hdj.symm⟩, fun ⟨⟨ho, hf⟩, hdj⟩ => ⟨ho, hf, hdj.symm⟩⟩
  rw [hrhs_T]
  have hspl_of : ∀ z ∈ All.filter (fun z => reqClosure L₀ p x z.1.2 = T),
      Splittable hd Q ε h p x w Q_T z := by
    intro z hz
    have hreq : reqClosure L₀ p x z.1.2 = T := (mem_filter.mp hz).2
    have hprops := reqClosure_split_props L₀ p x z.1.2
    rw [hreq] at hprops
    refine ⟨hprops.2.2.2, fun I hI hQT => ?_⟩
    have hI2 : I ∈ z.1.2.filter (fun J => !Q_T J) := List.mem_filter.mpr ⟨hI, by simp [hQT]⟩
    rw [(hprops.2.2.1 I hI2).1]; decide
  refine Finset.sum_bij (fun z hz => (e ⟨z, hspl_of z hz⟩).1) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hAll, hreq⟩ := mem_filter.mp hz
    obtain ⟨_, hkey, hsig, hfootS⟩ := mem_filter.mp hAll
    have hspec := he ⟨z, hspl_of z hz⟩
    dsimp only at hspec
    obtain ⟨hperm, hs1, hs2, hfoot_u, _⟩ := hspec
    have hprops := reqClosure_split_props L₀ p x z.1.2
    rw [hreq] at hprops
    have hfoot1 : Fibre.footprint L₀ (e ⟨z, hspl_of z hz⟩).1.1.1.2 = T := by
      rw [← footprint_of_forall2_sites hs1]; exact hprops.1
    have hpure1 : PureReq L₀ p x (e ⟨z, hspl_of z hz⟩).1.1.1.2 :=
      (pureReq_of_forall2_sites hs1).mp hprops.2.1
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
    have hm1 : (e ⟨z, hspl_of z hz⟩).1.1 ∈ P₁ :=
      mem_filter.mpr ⟨mem_univ _, hpure1, hsig1, hkey1, hfoot1⟩
    have hm2 : (e ⟨z, hspl_of z hz⟩).1.2 ∈ P₂ :=
      mem_filter.mpr ⟨mem_univ _, hopt2, hfoot2⟩
    exact mem_product.mpr ⟨hm1, hm2⟩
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
    have hreq : reqClosure L₀ p x z.1.1.2 = T := by
      refine reqClosure_eq_of_split L₀ p x z.1.1.2 T
        ((footprint_of_forall2_sites hs1).trans hfoot1)
        ((pureReq_of_forall2_sites hs1).mpr hp1)
        ((isOpt_of_forall2_sites hs2).mpr ho2) ?_
      rw [footprint_of_forall2_sites hs2]
      exact disjoint_left.mpr fun s hsT hs2 => (mem_sdiff.mp (hfoot2 hs2)).2 hsT
    exact ⟨z.1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hkey, hsig, hfootS⟩, hreq⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨(z₁, z₂), hmg⟩)⟩
  · intro z hz
    have hspec := he ⟨z, hspl_of z hz⟩
    dsimp only at hspec
    obtain ⟨hperm, hs1, hs2, _, _⟩ := hspec
    have hreq : reqClosure L₀ p x z.1.2 = T := (mem_filter.mp hz).2
    have hprops := reqClosure_split_props L₀ p x z.1.2
    rw [hreq] at hprops
    have hopt2 : isOpt L₀ p x (e ⟨z, hspl_of z hz⟩).1.2.1.2 :=
      (isOpt_of_forall2_sites hs2).mp hprops.2.2.1
    exact rawExact_mul_of_perm_darts hd Q ε h p x w η a u z_v v θ hopt2 hperm hs1 hs2

open Classical in
/-- **Direct upper bound on `Connected.cost (Fibre.optional) (Fibre.restrict D k) δ`**
over purely-required placed configurations `PlacedReq(D, k)`. -/
theorem cost_restrict_le_placedReq (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) {δ α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ q : D8.Dart x,
      ∑ γ ∈ (univ : Finset (OptComp hd Q ε h p x w)).filter (fun γ => q ∈ optQ hd Q ε h p x w γ),
        ‖optW hd Q ε h p x w η a u z_v v θ γ‖ *
          Real.exp (δ * ((optF hd Q ε h p x w γ).card : ℝ)) *
          (1 + α) ^ (optQ hd Q ε h p x w γ).card ≤ α) :
    Connected.cost (Fibre.optional hd Q ε h p x w η a u z_v v θ)
        (Fibre.restrict hd Q ε h p x w η a u z_v v θ D k) δ ≤
      ∑ r ∈ (univ : Finset (PlacedReq hd Q ε h p x w)).filter
          (fun r => sigOf L₀ p x w r.1.1.2 = D ∧ Copies.key L₀ p x.P w r.1.1.2 = k),
        ‖rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2‖ *
          Real.exp (δ * ((Fibre.footprint L₀ r.1.1.2).card : ℝ)) *
          (1 + α) ^ (matDarts x r.1.1.2).card := by
  have hfun : Fibre.optional hd Q ε h p x w η a u z_v v θ =
      (optGas hd Q ε h p x w η a u z_v v θ).Z :=
    funext fun S => optional_eq_mkDartGas hd Q ε h p x w η a u z_v v θ hx hw S
  rw [hfun]
  exact DartHardCore.cost_le_dartHardCore (optGas hd Q ε h p x w η a u z_v v θ)
    (restrict_dartHardCore hd Q ε h p x w η a u z_v v θ hx hw D k) hα0 (fun q => by
      dsimp only [optGas, DartHardCore.mkDartGas]
      exact hα q)

end RestrictFactor

end CritFPTAS.CA1V2J.P16.altAgy.W2
end
