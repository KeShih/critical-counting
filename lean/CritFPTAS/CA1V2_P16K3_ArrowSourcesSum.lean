import CritFPTAS.CA1V2_P16K3_ArrowTimePrice

/-! # Sums over canonical records via one empty history per record

The witness for a single record is taken inside its joint decoration.
No claim that a row can already be wired on its own is needed.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest P7K P21
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

def Source (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (z : Path.Index d x.t × Part d x.t) : Prop :=
  z.1 ∈ Path.indices L p x ∅ ∧
  (∃ B, [B] ∈ D4.group L.block.g (Path.replayAt L p x ∅ z.1)
      (Path.replayAt L p x ∅ z.1).work [] ∧
    z.2.hist = D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ z.1) B) ∧
  ∃ c, Context L p x w c ∧ isOpt L p x c ∧ z.2 ∈ c ∧ ∀ I ∈ c, EmptySource L p x I

theorem to_sources
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Context L p x w c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L p x I)
    (T : Finset (CanonPart d x.t)) (hT : T ⊆ G.biUnion id) :
    ∃ S : Finset (Path.Index d x.t × Part d x.t),
      (∀ z ∈ S, Source L p x w z ∧ canonPart L p z.2 ∈ T) ∧
      ∀ f : CanonPart d x.t → ℝ, ∑ u ∈ T, f u = ∑ z ∈ S, f (canonPart L p z.2) := by
  have hh (u : ↥T) :
      ∃ z : Path.Index d x.t × Part d x.t, Source L p x w z ∧ canonPart L p z.2 = u.val := by
    obtain ⟨B,hB,hu⟩ := mem_biUnion.mp (hT u.property)
    obtain ⟨c,hc,ho,hb,_,hs⟩ := hG B hB
    obtain ⟨I,hI,he⟩ := List.mem_map.mp (List.mem_toFinset.mp (hb.1 hu))
    obtain ⟨b,idx,hi⟩ := hs I hI
    exact ⟨(idx.val,I),⟨idx.property.1,⟨b,idx.property.2,hi⟩,c,hc,ho,hI,hs⟩,he⟩
  choose y hy using hh
  have hinj : Function.Injective y := by
    intro u v he
    exact Subtype.ext ((hy u).2.symm.trans ((congrArg (fun z => canonPart L p z.2) he).trans (hy v).2))
  refine ⟨T.attach.image y,?_,?_⟩
  · intro z hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    exact ⟨(hy u).1,(hy u).2.symm ▸ u.property⟩
  · intro f
    rw [sum_image hinj.injOn]
    simp_rw [fun u => (hy u).2]
    exact (sum_attach T f).symm

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
