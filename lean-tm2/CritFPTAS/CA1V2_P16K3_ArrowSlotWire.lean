import CritFPTAS.CA1V2_P16K3_ArrowSlot
import CritFPTAS.CA1V2_P16K3_ArrowWire

/-! Cost of restoring the target, receiver and first-hit witness in a
single coordinate of a fixed spine projection. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest P7K.S2w
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {d k : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  (D : Finset (CanonPart d x.t)) (G : Finset (Finset (CanonPart d x.t)))
  (mark : CanonPart d x.t → Prop) (r : Fin (k+1))
  {β : Type*} [DecidableEq β] (label : (Fin (k+1) → CanonPart d x.t) → β)
  (piv : β → Fin (k+1) → ℕ) (start : β → Fin (k+1) → Option ℕ)
  (row : β → Fin (k+1) → D4.Inc d)

local notation "T₀" => (menu D mark (Spine G) k r)

theorem slot_wire_sum_on
    (S : Finset (Fin (k+1) → CanonPart d x.t)) (hS : ∀ u ∈ S, Spine G k r u)
    (hG : ∀ B ∈ G, ∃ c, Context L p x w c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) B ∧ Cluster.Linked adj B)
    (hlab : ∀ u ∈ S, ∀ i, (node (u i)).1 = piv (label u) i ∧
      (u i).core.recd.base.strPiv.head? = start (label u) i ∧
      ∀ q, Terminal (u i).core.recd q → unw q = row (label u) i)
    (b : β) (i : Fin (k+1)) (f : CanonPart d x.t → ℝ) (A : ℝ)
    (hf : ∀ v ∈ slot S label b i, 0 ≤ f v) (ha : 0 ≤ A)
    (hA : ∀ q ∈ wireMenu L x w (piv b (ArrowForest.step r i)) (start b (ArrowForest.step r i))
        (row b (ArrowForest.step r i)) (row b i),
      ∑ v ∈ (slot S label b i).filter (fun v => Terminal v.core.recd q), f v ≤ A) :
    ∑ v ∈ slot S label b i, f v ≤ 2 * A := by
  let j := ArrowForest.step r i
  let K := wireMenu L x w (piv b j) (start b j) (row b j) (row b i)
  have hcover (v : CanonPart d x.t) (hv : v ∈ slot S label b i) :
      ∃ q ∈ K, Terminal v.core.recd q := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨hut,hb⟩ := mem_filter.mp hu
    have hsp : Spine G k r u := hS u hut
    obtain ⟨B,hB,hm⟩ := hsp.block
    obtain ⟨c,hc,ho,hcB,-⟩ := hG B hB
    have hterm (l : Fin (k+1)) : ∃ q, Terminal (u l).core.recd q := by
      obtain ⟨I,hI,he⟩ := List.mem_map.mp (List.mem_toFinset.mp (hcB.1 (hm l)))
      rw [← he]
      exact (hc.unique_terminal ho hI).exists
    obtain ⟨q,hq⟩ := hterm i
    obtain ⟨y,hy⟩ := hterm j
    have hwire := hc.wire_menu ho (hcB.1 (hm i)) (hcB.1 (hm j)) (hsp.edge i) hq hy
    obtain ⟨hp,hs,hy'⟩ := hlab u hut j
    rw [hp,hs,hy' y hy,(hlab u hut i).2.2 q hq,hb] at hwire
    exact ⟨q,hwire,hq⟩
  refine le_trans (b := ∑ q ∈ K, ∑ v ∈ (slot S label b i).filter
      (fun v => Terminal v.core.recd q), f v) ?_ ?_
  · simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨q,hq,hv'⟩ := hcover v hv
    have hn (z : D4.Inc d) (_ : z ∈ K) : 0 ≤ if Terminal v.core.recd z then f v else 0 := by
      split <;> [exact hf v hv; exact le_rfl]
    refine le_trans ?_ (single_le_sum hn hq)
    rw [if_pos hv']
  · refine (sum_le_sum hA).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hcard : K.card ≤ 2 := wireMenu_card ..
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ha


theorem slot_wire_sum
    (hG : ∀ B ∈ G, ∃ c, Context L p x w c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) B ∧ Cluster.Linked adj B)
    (hlab : ∀ u ∈ T₀, ∀ i, (node (u i)).1 = piv (label u) i ∧
      (u i).core.recd.base.strPiv.head? = start (label u) i ∧
      ∀ q, Terminal (u i).core.recd q → unw q = row (label u) i)
    (b : β) (i : Fin (k+1)) (f : CanonPart d x.t → ℝ) (A : ℝ)
    (hf : ∀ v ∈ slot T₀ label b i, 0 ≤ f v) (ha : 0 ≤ A)
    (hA : ∀ q ∈ wireMenu L x w (piv b (ArrowForest.step r i)) (start b (ArrowForest.step r i))
        (row b (ArrowForest.step r i)) (row b i),
      ∑ v ∈ (slot T₀ label b i).filter (fun v => Terminal v.core.recd q), f v ≤ A) :
    ∑ v ∈ slot T₀ label b i, f v ≤ 2 * A := by
  exact slot_wire_sum_on G r label piv start row T₀
    (fun _ hu => (mem_filter.mp hu).2.2.2) hG hlab b i f A hf ha hA

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
