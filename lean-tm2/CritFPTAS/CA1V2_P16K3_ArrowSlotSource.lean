import CritFPTAS.CA1V2_P16K3_ArrowSourcesSum
import CritFPTAS.CA1V2_P16K3_ArrowLabel

/-!
# Applying a row estimate inside a fixed label fibre

The witness for every row is kept, so estimates may also use any geometric
constraint proved on actual spines. The price is only requested on nonempty
sets of rows.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest P7K P21
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d k : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem label_pivot_sum (j : Fin x.t) (f : WireLabel d x.t → ℝ) :
    ∑ z ∈ univ.filter (fun z : ↥(labelMenu L x w) => z.val.1 = j), f z.val =
      ∑ s, ∑ q ∈ (D4.atSlot L x w j.val j.val none s).toFinset, f (j,s,q) := by
  rw [← label_at_pivot j f]
  apply sum_bij (fun z _ => z.val)
  · intro z hz
    exact mem_filter.mpr ⟨z.property,(mem_filter.mp hz).2⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro l hl
    obtain ⟨h,h'⟩ := mem_filter.mp hl
    exact ⟨⟨l,h⟩,mem_filter.mpr ⟨mem_univ _,h'⟩,rfl⟩
  · exact fun _ _ => rfl

variable {β : Type*} [DecidableEq β] {r : Fin (k+1)}
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Context L p x w c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L p x I)
    {S : Finset (Fin (k+1) → CanonPart d x.t)} (hS : ∀ u ∈ S, Spine G k r u)
    (lab : (Fin (k+1) → CanonPart d x.t) → β) (ℓ : β) (i : Fin (k+1))
    (q : D4.Inc d)

include hG hS in
theorem slot_to_sources :
    ∃ U : Finset (Path.Index d x.t × Part d x.t),
      (∀ y ∈ U, Source L p x w y ∧ Terminal y.2.recd q ∧
        ∃ u ∈ S, lab u = ℓ ∧ u i = canonPart L p y.2) ∧
      ∀ f : CanonPart d x.t → ℝ,
        ∑ v ∈ (slot S lab ℓ i).filter (fun v => Terminal v.core.recd q), f v =
          ∑ y ∈ U, f (canonPart L p y.2) := by
  let T := (slot S lab ℓ i).filter (fun v => Terminal v.core.recd q)
  have ht : T ⊆ G.biUnion id := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    obtain ⟨B,hB,hb⟩ := (hS u (mem_filter.mp hu).1).block
    exact mem_biUnion.mpr ⟨B,hB,hb i⟩
  obtain ⟨U,hU,he⟩ := to_sources G hG T ht
  refine ⟨U,?_,he⟩
  intro y hy
  obtain ⟨hs,hT⟩ := hU y hy
  obtain ⟨hv,hq⟩ := mem_filter.mp hT
  obtain ⟨u,hu,hu'⟩ := mem_image.mp hv
  exact ⟨hs,hq,u,(mem_filter.mp hu).1,(mem_filter.mp hu).2,hu'⟩

include hG hS in
theorem slot_source_le (f : CanonPart d x.t → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ U : Finset (Path.Index d x.t × Part d x.t), U.Nonempty →
      (∀ y ∈ U, Source L p x w y ∧ Terminal y.2.recd q ∧
        ∃ u ∈ S, lab u = ℓ ∧ u i = canonPart L p y.2) →
      ∑ y ∈ U, f (canonPart L p y.2) ≤ C) :
    ∑ v ∈ (slot S lab ℓ i).filter (fun v => Terminal v.core.recd q), f v ≤ C := by
  obtain ⟨U,hU,he⟩ := slot_to_sources G hG hS lab ℓ i q
  rw [he]
  rcases U.eq_empty_or_nonempty with h|h
  · rwa [h,sum_empty]
  exact hA U h hU

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
