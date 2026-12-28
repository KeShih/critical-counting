import CritFPTAS.CA1V2_P22_Retained

/-!
# CA-1 v2, P22. From typed exclusion to physical components

Extract the pairwise tests of a surviving list. A family of connected
reports covering the parts and signs and passing these tests is the
unique physical decomposition. In grade zero the selected reports
give such a family directly on the actual word.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22
open Finset AH AH.N ReadoutAsm CA2 SC.Phi D7 D11 Trace Dictionary
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Base L p x)

namespace Components
variable (c : Parts x) (T : D11.Signs L p x)

def footprint (B : Block L p x c) :=
  B.1.biUnion (fun i => partSites L p x w (c.get i)) ∪ B.2.biUnion (signSites L p x w)

theorem footprint_eq (B : Block L p x c) :
    footprint L p x w c B = (family L p x w c B).biUnion id := by
  simp [footprint,family,Finset.union_biUnion,Finset.image_biUnion]

private theorem nonempty_of_ne (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hc : c ∈ recorded L p x w) (ht : T ∈ subsets L p x w c)
    (B : Block L p x c) (hb : B.2 ⊆ T) (hne : B ≠ (∅,∅)) :
    (footprint L p x w c B).Nonempty := by
  rcases eq_empty_or_nonempty B.1 with he|⟨i,hi⟩
  · have hh : B.2 ≠ ∅ := fun h => hne (Prod.ext he h)
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hh
    obtain ⟨z,hz⟩ := sign_nonempty L p x w c T hw ht a (hb ha)
    exact ⟨z,mem_union_right _ (mem_biUnion.mpr ⟨a,ha,hz⟩)⟩
  · obtain ⟨z,hz⟩ := part_nonempty L p x w c hg hc i
    exact ⟨z,mem_union_left _ (mem_biUnion.mpr ⟨i,hi,hz⟩)⟩

theorem partition_of_marks (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hc : c ∈ recorded L p x w) (ht : T ∈ subsets L p x w c)
    (F : Finset (Block L p x c))
    (h₁ : F.biUnion Prod.fst = univ) (h₂ : F.biUnion Prod.snd = T)
    (h : ∀ B ∈ F, connected (footprints L p x w (sub L p x c B).parts B.2))
    (hd : (F : Set (Block L p x c)).Pairwise (fun A B =>
      Disjoint (marks L p x w (sub L p x c A)) (marks L p x w (sub L p x c B)))) :
    Partition L p x w c T F := by
  refine ⟨?_,?_,h₁,h₂⟩
  · intro B hb
    change Block L p x c at B
    have ht' : B.2 ⊆ T := by
      rw [← h₂]
      exact fun _ ha => mem_biUnion.mpr ⟨B,hb,ha⟩
    have hh := h B hb
    rw [connected,sub_family] at hh
    constructor
    · intro he
      change B = ((∅,∅) : Block L p x c) at he
      have := hh.1
      simp [he,family] at this
    intro R hr S hs hne hlt hdis
    change Finset (Fin c.length) at R
    change D11.Signs L p x at S
    change R ⊆ B.1 at hr
    change S ⊆ B.2 at hs
    let A : Block L p x c := (R,S)
    let D : Block L p x c := (B.1 \ R,B.2 \ S)
    change Disjoint (footprint L p x w c A) (footprint L p x w c D) at hdis
    have hn : D ≠ (∅,∅) := by
      intro he
      have hR : B.1 \ R = ∅ := congrArg Prod.fst he
      have hS : B.2 \ S = ∅ := congrArg Prod.snd he
      exact hlt (Prod.ext (Subset.antisymm hr (sdiff_eq_empty_iff_subset.mp hR))
        (Subset.antisymm hs (sdiff_eq_empty_iff_subset.mp hS)))
    have ha := nonempty_of_ne L p x w c T hg hw hc ht A (Subset.trans hs ht') hne
    have hD := nonempty_of_ne L p x w c T hg hw hc ht D (Subset.trans sdiff_subset ht') hn
    have hsub : family L p x w c A ⊆ family L p x w c B :=
      union_subset_union (image_subset_image hr) (image_subset_image hs)
    have hrest : family L p x w c B \ family L p x w c A ⊆ family L p x w c D := by
      intro z hz
      obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
      rcases mem_union.mp hz with hz|hz
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr
          ⟨hi,fun h => hn (mem_union_left _ (mem_image_of_mem _ h))⟩))
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr
          ⟨hi,fun h => hn (mem_union_right _ (mem_image_of_mem _ h))⟩))
    apply hh.2 _ (mem_powerset.mpr hsub)
    · obtain ⟨v,hv⟩ := ha
      rw [footprint_eq] at hv
      obtain ⟨U,hU,_⟩ := mem_biUnion.mp hv
      exact ⟨U,hU⟩
    · intro he
      have hsubD : footprint L p x w c D ⊆ footprint L p x w c A := by
        rw [footprint_eq,footprint_eq,he]
        exact biUnion_subset_biUnion_of_subset_left id
          (union_subset_union (image_subset_image sdiff_subset) (image_subset_image sdiff_subset))
      obtain ⟨z,hz⟩ := hD
      exact disjoint_left.mp hdis (hsubD hz) hz
    · rw [footprint_eq,footprint_eq] at hdis
      exact hdis.mono_right (biUnion_subset_biUnion_of_subset_left id hrest)
  · intro A ha B hb hne
    change Block L p x c at A B
    change Disjoint (footprint L p x w c A) (footprint L p x w c B)
    rw [footprint_eq,footprint_eq,← marks_eq,← marks_eq]
    exact hd ha hb hne

end Components

namespace RecordSum

def names (a : Origin L p x) := identifiers L p x a.2.1 a.2.2

theorem names_sub (ls : List (Origin L p x)) (a : Origin L p x) (ha : a ∈ ls) :
    names L p x a ⊆ ids L p x ls := by
  induction ls with
  | nil => contradiction
  | cons b l ih =>
    change names L p x a ⊆ names L p x b + ids L p x l
    intro i hi
    rw [Multiset.mem_add]
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Or.inl hi
    · exact Or.inr (ih ha hi)

theorem separate_names (ls : List (Origin L p x)) (h : (ids L p x ls).Nodup) :
    ls.Pairwise (fun a b => Disjoint (names L p x a) (names L p x b)) := by
  induction ls with
  | nil => exact .nil
  | cons a ls ih =>
    change (names L p x a + ids L p x ls).Nodup at h
    obtain ⟨_,ht,hd⟩ := Multiset.nodup_add.mp h
    exact List.pairwise_cons.mpr ⟨fun b hb =>
      Multiset.disjoint_of_subset_right (names_sub L p x ls b hb) hd,ih ht⟩

theorem mark_mem (a : Origin L p x) {z : x.V}
    (hz : z ∈ marks L p x a.2.1 a.2.2) : Sum.inl z ∈ names L p x a := by
  exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map.mpr ⟨_,mem_toList.mpr hz,rfl⟩)))))

theorem sign_mem (a : Origin L p x) {z : SignAddr L p x}
    (hz : z ∈ a.2.2.neg) : negId z ∈ names L p x a := by
  exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem_toList.mpr hz,rfl⟩)))))

theorem neg_sub {ls : List (Origin L p x)} {T : D11.Signs L p x} (h : correct L p x w T ls)
    {a : Origin L p x} (ha : a ∈ ls) : a.2.2.neg ⊆ T := by
  rw [← h.2.1]
  exact fun _ hz => List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,ha,mem_toList.mpr hz⟩)

theorem separate_marks (ls : List (Origin L p x)) (h : (ids L p x ls).Nodup) :
    ls.Pairwise (fun a b => Disjoint (marks L p x a.2.1 a.2.2) (marks L p x b.2.1 b.2.2)) :=
  (separate_names L p x ls h).imp fun {a b} hab =>
    disjoint_left.mpr fun _ hz ht =>
      Multiset.disjoint_left.mp hab (mark_mem L p x a hz) (mark_mem L p x b ht)

theorem separate_signs (ls : List (Origin L p x)) (h : (ids L p x ls).Nodup) :
    ls.Pairwise (fun a b => Disjoint a.2.2.neg b.2.2.neg) :=
  (separate_names L p x ls h).imp fun {a b} hab =>
    disjoint_left.mpr fun _ hz ht =>
      Multiset.disjoint_left.mp hab (sign_mem L p x a hz) (sign_mem L p x b ht)

end RecordSum
end CritFPTAS.CA1V2J.P22
end
