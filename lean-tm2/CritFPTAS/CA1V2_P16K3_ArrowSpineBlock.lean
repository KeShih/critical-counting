import CritFPTAS.CA1V2_P16K3_ArrowBlock
import CritFPTAS.CA1V2_P16K3_ArrowSpine

/-!
# Spine sum for actual optional blocks

The marked orbit retains its order, pivot injectivity and the common
block witness. This allows the geometric restrictions of the original
placement to be used after summation over the incoming branches.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d t : ℕ}

def Scalar (v : CanonPart d t) : Prop := channel v .phys ∨ channel v .aux

structure Spine (G : Finset (Finset (CanonPart d t))) (k : ℕ) (r : Fin (k+1))
    (u : Fin (k+1) → CanonPart d t) : Prop where
  block : ∃ B ∈ G, ∀ i, u i ∈ B
  pivots : Injective fun i => (node (u i)).1
  edge : ∀ i, Parent (u i) (u (ArrowForest.step r i))
  path : ∀ i < r, Scalar (u i)
  cycle : (r = Fin.last k ∧ channel (u r) .fore) ∨
    (∀ i ≥ r, Scalar (u i)) ∨ (r < Fin.last k ∧ ∀ i ≥ r, channel (u i) .mat)

variable {L : Plan d} {p : Par} {x : Instc d} {word : Word d x.t}

theorem spine_sum (D : Finset (CanonPart d x.t)) (G : Finset (Finset (CanonPart d x.t)))
    (R : CanonPart d x.t → CanonPart d x.t → Prop) (w a : CanonPart d x.t → ℝ)
    (mark : CanonPart d x.t → Prop)
    (hG : ∀ B ∈ G, ∃ c, Context L p x word c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) B ∧ Cluster.Linked adj B)
    (hR : ∀ B ∈ G, ∀ u ∈ B, ∀ v ∈ B, Parent u v → Scalar u → R u v)
    (hw : ∀ u ∈ D, 0 ≤ w u)
    (hload : ∀ v, ∑ u ∈ D.filter (fun u => R u v), w u * Real.exp (a u) ≤ a v)
    (hD : ∀ B ∈ G, B ⊆ D) :
    ∑ B ∈ G.filter (fun B => ∃ u ∈ B, mark u), ∏ u ∈ B, w u ≤
      ∑ k ∈ range D.card, ∑ r : Fin (k+1), ∑ u ∈ menu D mark (Spine G) k r,
        ∏ i, w (u i) * Real.exp (a (u i)) := by
  apply sum_spines D R w a mark (Spine G) G hw hload hD
  intro B hB z _
  obtain ⟨c,hc,ho,hb,hl⟩ := hG B hB
  obtain ⟨π,hp,hshape⟩ := hc.component_shape ho hb hl
  have reach : ReachesCycle π := by
    rcases hshape with ⟨root,-,-,hr,hu,-⟩|⟨-,⟨k,-,cyc,-,hu,hr⟩,-⟩
    · intro v hv u
      rw [(hu v).mp hv]
      exact hr u
    · intro v hv u
      obtain ⟨i,rfl⟩ := (hu v).mp hv
      exact hr u i
  have scalar (v : B) (hv : v ∉ periodicPts π) : Scalar v.val := by
    rcases hp v with ⟨-,he,-⟩|⟨-,⟨hm,-⟩|hs⟩
    · exact (hv (mk_mem_periodicPts (n := 1) Nat.one_pos (show π v = v from
        Subtype.ext he))).elim
    · exact (hv (hc.matrix_periodic ho hb hp _ hm)).elim
    · exact hs
  refine ⟨π,reach,fun v hv => hR B hB v.val v.property (π v).val (π v).property
    (hp v) (scalar v hv),?_⟩
  intro k r u orb _
  refine ⟨⟨B,hB,fun i => (u i).property⟩,?_,?_,?_,?_⟩
  · intro i j he
    exact orb.inj (Subtype.ext (hc.node_inj (hb.1 (u i).property) (hb.1 (u j).property) he))
  · intro i
    rw [← orb.next]
    exact hp _
  · intro i hi
    exact scalar _ fun h => (not_le.mpr hi) ((orb.per i).mp h)
  · rcases hshape with ⟨root,hfore,-,-,hu,-⟩|⟨-,-,hs|hm⟩
    · have her := (hu _).mp ((orb.per r).mpr le_rfl)
      have hel := (hu _).mp ((orb.per (Fin.last k)).mpr (Fin.le_last r))
      exact .inl ⟨orb.inj (her.trans hel.symm),by rw [her]; exact hfore⟩
    · exact .inr (.inl fun i _ => hs _)
    · have hmat (i : Fin (k+1)) (hi : r ≤ i) : channel (u i).val .mat :=
        (hm _).mp ((orb.per i).mpr hi)
      have hne := (hc.matrix_step ho hb hp _ (hmat (Fin.last k) (Fin.le_last r))).2
      refine .inr (.inr ⟨lt_of_le_of_ne (Fin.le_last r) ?_,hmat⟩)
      intro he
      apply hne
      rw [orb.next,he]
      simp [ArrowForest.step]

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
