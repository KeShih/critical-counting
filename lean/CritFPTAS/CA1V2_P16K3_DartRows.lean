import CritFPTAS.CA1V2_P16K3_DartCycle
/-! Convert eligible adjacent records to row keys. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest ConcreteC
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m k : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (M : Fin (x.t+1) → ℝ)
    (G : Finset (Finset (CanonPart d x.t)))
    (D : Finset (CanonPart d x.t)) (cost : CanonPart d x.t → ℕ)
local notation "L₀" => (plan hd Q ε h)
local notation "Live₀" => (activeCycles hd Q ε h p x w η M)
local notation "X₀" => (fun k l => Live₀ (dartCycles hd Q ε h x w G D cost k l))

def outKey (x : Instc d) (b : Key x) (v : CanonPart d x.t) :=
  ∃ e, MatrixEnd v e ∧ b.1 = e.1.pos ∧ D4.mainLeg e.1 = b.2.map vEnc

def inKey (x : Instc d) (b : Key x) (u : CanonPart d x.t) :=
  ∃ f, MatrixEnd u f ∧ b.1 = f.1.pos ∧ b.2.map vEnc <+: D4.testLeg f.1 ∧
    P22.K.A2.CX.lastSite x (D4.testLeg f.1) = b.2.getLast?.getD x.P.root

theorem PortMatch.rows {L : Plan d} {x : Instc d} {w : Word d x.t}
    {z : D8.Dart x} {u v : CanonPart d x.t} {r s : ℕ} {a b : Key x}
    (h : PortMatch L x w z u v r s a b) :
    outKey x a v ∧ inKey x b u := by
  obtain ⟨_,_,_,_,_,f,e,hf,he,_,_,_,hi,hj,hmain,hpre,hend⟩ := h
  exact ⟨⟨e,he,hi,hmain⟩,f,hf,hj,hpre,hend⟩

theorem active_contact (hw : x.P.live w)
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    {l : DartLabel} {u : Fin (k+1) → CanonPart d x.t}
    (hu : u ∈ X₀ k l) (i : Fin (k+1)) :
    ∃ z, ∃ r ∈ range (Fintype.card x.V), ∃ s ∈ range (Fintype.card x.V),
      ∃ b c, PortMatch L₀ x w z (u i) (u (step 0 i)) r s b c := by
  obtain ⟨hu,hn⟩ := mem_filter.mp hu
  obtain ⟨_,hs,hmat,_⟩ := dartCycles_matrix hd Q ε h p x w G D cost hG hu
  obtain ⟨B,hB,hB'⟩ := hs.block
  obtain ⟨c,hc,ho,hsub,_⟩ := hG B hB
  obtain ⟨f,hf⟩ := hmat i
  have hp := hs.edge i
  have hm (i) := hsub.1 (hB' i)
  obtain ⟨_,e,he,hfe,hq,_⟩ := hc.matrix_link ho (hm _) (hm _) hp hf
  obtain ⟨r,hr,s,hss,b,hb,a,ha,h₁,h₂,hmeet,rest⟩ :=
    hc.contact_keys hd η (le_trans (by decide : 1 ≤ 4) (D0.stopSlope_ge hd)) rfl ho hw
      (hm _) (hm _) hp hf he rfl
      (major_active hd Q ε h p x w η M (hn _) hf.1.1)
      (major_active hd Q ε h p x w η M (hn _) he.1.1)
  exact ⟨_,r,hr,s,hss,b,a,hb,ha,h₁,h₂,hmeet,f,e,hf,he,hfe,hq,rfl,rest⟩

theorem active_row
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    {l : DartLabel} {u : Fin (k+1) → CanonPart d x.t}
    (hu : u ∈ X₀ k l) (i : Fin (k+1)) :
    u i ∈ D ∧ ∃! e, MatrixEnd (u i) e := by
  have hu' := (mem_filter.mp hu).1
  obtain ⟨_,hs,hmat,_⟩ := dartCycles_matrix hd Q ε h p x w G D cost hG hu'
  obtain ⟨B,hB,hB'⟩ := hs.block
  obtain ⟨c,hc,ho,hsub,_⟩ := hG B hB
  obtain ⟨f,hf⟩ := hmat i
  obtain ⟨_,_,hY⟩ := mem_biUnion.mp hu'
  exact ⟨Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp hY).1).1 i,
    f,hf,fun e he => hc.end_unique ho (hsub.1 (hB' i)) he hf⟩

include hd in
theorem nominal_sum {α : Type*} (r : ℕ) (S T : Finset α) (v : α → ℝ)
    (hv : ∀ t, 0 ≤ v t) (A : ℝ) (hs : S ⊆ T)
    (ht : ∑ t ∈ T, v t ≤ A * nominal d r) :
    (d : ℝ)^r * ∑ t ∈ S, v t ≤ A := by
  have hn : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => hv _)).trans ht) (by positivity : 0 ≤ (d : ℝ)^r)).trans_eq ?_
  rw [nominal,inv_pow,mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ hn),mul_one]

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
