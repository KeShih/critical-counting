import CritFPTAS.CA1V2_P16K3_ArrowTimePrice
import CritFPTAS.CA1V2_P16K3_ArrowSlotWire
import CritFPTAS.CA1V2_P16K3_ArrowDiagram

/-! An actual spine, restricted to a fixed set of modes, contributes at
most the grouped diagram price. Each complete terminal is summed only
after its receiving pivot and receiving label have been fixed. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest P7K CritFPTAS.SCGen
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d k : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

theorem Context.head_profile (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : Context L p x w c) (ho : isOpt L p x c)
    (hs : ∀ I ∈ c, EmptySource L p x I)
    {u : CanonPart d x.t} (hu : u ∈ records L p c) :
    u.core.recd.base.strPiv.head? = firstPivot (node u).1 u.core.recd.base.Gst := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  suffices hp : ∀ i ∈ I.recd.base.strPiv, i < I.recd.base.tmark from head_of_strict _ hp
  obtain ⟨B,idx,hidx⟩ := hs I hI
  obtain ⟨v,ht,hcd,-,-,hp⟩ := hc.profile_data ho hI
  rw [hidx,S3w.restrict_terminal] at ht
  rw [hp,hidx]
  have hbounds := (empty_single_cd_pivots hd L p x hr hg idx.property.1 idx.property.2 ht hcd).2.2.2.2
  exact fun i hi => (hbounds i hi).2

theorem project_wire_pivot
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Context L p x w c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L p x I)
    (D : Diagram (Fin (k+1)) Λ) (hD : D.Pos) (ℓ₀ : Λ)
    (r : Fin (k+1)) (hπ : D.π = ArrowForest.step r)
    (piv : Λ → Fin x.t) (j : Fin x.t)
    (gap : Fin (k+1) → Λ → ℕ) (row : Fin (k+1) → Λ → D4.Inc d)
    (S : Finset (Fin (k+1) → CanonPart d x.t))
    (hS : ∀ u ∈ S, pivotAt j (u 0) ∧ Spine G k r u)
    (lab : (Fin (k+1) → CanonPart d x.t) → Fin (k+1) → Λ)
    (hlab : ∀ u ∈ S, ∀ i, (node (u i)).1 = (piv (lab u i)).val ∧
      (u i).core.recd.base.Gst = gap i (lab u i) ∧
      ∀ q, Terminal (u i).core.recd q → S2w.unw q = row i (lab u i))
    (f : (Fin (k+1) → CanonPart d x.t) → ℝ) (ρ : ℝ)
    (W : (Fin (k+1) → Λ) → Fin (k+1) → CanonPart d x.t → ℝ)
    (hρ : 0 ≤ ρ)
    (hW : ∀ ℓ ∈ S.image lab, ∀ i, ∀ u ∈ slot S lab ℓ i, 0 ≤ W ℓ i u)
    (hf : ∀ u ∈ S, f u ≤ ρ * ∏ i, W (lab u) i (u i))
    (hA : ∀ ℓ ∈ S.image lab, ∀ i, ∀ q ∈ wireMenu L x w (piv (ℓ (D.π i))).val
      (firstPivot (piv (ℓ (D.π i))).val (gap (D.π i) (ℓ (D.π i))))
      (row (D.π i) (ℓ (D.π i))) (row i (ℓ i)),
      ∑ u ∈ (slot S lab ℓ i).filter (fun u => Terminal u.core.recd q), W ℓ i u ≤
        D.μ i (ℓ i) * D.A i (ℓ i) (ℓ (D.π i)) / 2) :
    ∑ u ∈ S, f u ≤ ρ *
      ∑ z ∈ univ.filter (fun z => piv z = j), D.μ 0 z * (D.pin 0 z).massOn ℓ₀ univ := by
  refine project_pivot D hD ℓ₀ 0 piv j S lab f ρ W hρ ?_ hW hf ?_
  · exact fun u hu => Fin.ext ((hlab u hu 0).1.symm.trans (hS u hu).1)
  intro ℓ hℓ i
  have hn := mul_nonneg (hD.1 i (ℓ i)) (hD.2 i (ℓ i) (ℓ (D.π i)))
  refine le_trans (b := 2 * (D.μ i (ℓ i) * D.A i (ℓ i) (ℓ (D.π i)) / 2)) ?_ (by linarith)
  refine slot_wire_sum_on G r lab (fun v j => (piv (v j)).val)
    (fun v j => firstPivot (piv (v j)).val (gap j (v j))) (fun v j => row j (v j))
    S (fun u hu => (hS u hu).2) (w := w) (p := p) (L := L) ?_ ?_
    ℓ i (W ℓ i) _ (hW ℓ hℓ i) (div_nonneg hn zero_le_two) ?_
  · intro B hB
    obtain ⟨c,hc,ho,hb,hl,-⟩ := hG B hB
    exact ⟨c,hc,ho,hb,hl⟩
  · intro u hu a
    obtain ⟨hp,hg',ht⟩ := hlab u hu a
    obtain ⟨B,hB,hm⟩ := (hS u hu).2.block
    obtain ⟨c,hc,ho,hb,-,hs⟩ := hG B hB
    refine ⟨hp,?_,ht⟩
    rw [hc.head_profile hd hr hg ho hs (hb.1 (hm a)),hp,hg']
  · rw [← hπ]
    exact hA ℓ hℓ i

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
