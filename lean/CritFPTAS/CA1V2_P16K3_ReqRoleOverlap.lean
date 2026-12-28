import CritFPTAS.CA1V2_P16K3_ReqRole
import CritFPTAS.CA1V2_P16K3_TrimBasis
import CritFPTAS.CA1V2_P16K3_Chosen

/-! Apply the two-load overlap estimate directly to real canonical components. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX Principal.Mixed
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "G₀" => (ReqSelf.goodSelf hd Q ε h p x w η)
local notation "Γ₀" => (CanonComp d x.t)
include hx hw

theorem nonempty {γ : Γ₀} (hγ : G₀ γ) : (encode γ).Nonempty := by
  obtain ⟨j,idx,_,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  obtain ⟨I,hI⟩ := List.exists_mem_of_ne_nil _ j.2.1
  unfold encode
  rw [← hj]
  exact ⟨_,mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem
    (f := canonPart L₀ p) hI),primary_mem _⟩⟩

theorem site_time {γ : Γ₀} (hγ : G₀ γ) :
    (encode γ).biUnion (f L₀) = Chosen.time L₀ γ := by
  simp only [site_union hd Q ε h x w η hx hw hγ,image_biUnion,Arrow.sites,Chosen.time]

theorem discounted (S : Finset Γ₀) (hs : ∀ γ ∈ S, G₀ γ)
    (wall : Finset (Atom d x.t) → Prop)
    (v : Atom d x.t → ℝ) (hv : ∀ a, 0 ≤ v a) (q : ℝ) (hq : 1 < q)
    (X Y : Fin (x.t+1) → ℝ) (hY : ∀ i, 0 ≤ Y i)
    (hXY : ∀ i, Cluster.load v (f L₀) adj (S.image encode) q i ≤ X i + Y i) :
    ∃ H : Fin (x.t+1) → ℝ, (∀ i, 0 ≤ H i) ∧
      (∑ i, H i) + (∑ γ ∈ S with ¬ Cluster.simple adj wall (encode γ),
        Chosen.discount L₀ H (fun δ => Cluster.wt v (encode δ)) γ) ≤
        (4 + 2 * (q-1)^2) * (∑ i, Cluster.fee (q-1) (X i) (Y i)) +
          ∑ U ∈ Cluster.blocks adj (S.image encode) with wall U, Cluster.raised v (f L₀) q U := by
  let G := S.image encode
  have hG : ∀ U ∈ G, U.Nonempty ∧ Cluster.Joined (f L₀) U := by
    intro U hU
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hU
    exact ⟨nonempty hd Q ε h p x w η hx hw (hs γ hγ),
      joined hd Q ε h p x w η hx hw (hs γ hγ)⟩
  have hb : ∀ B ∈ Cluster.blocks adj G, B.biUnion (f L₀) ⊆ B.biUnion (g L₀) := by
    intro B hB
    obtain ⟨U,hU,hb⟩ := mem_biUnion.mp hB
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hU
    exact (closed_union hd Q ε h x w η hx hw (hs γ hγ) (mem_filter.mp hb).2.1).subset
  have hsub : ∀ U ∈ G, U.biUnion (g L₀) ⊆ U.biUnion (f L₀) := by
    intro U _ i hi
    obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨a,ha,mem_union_left _ hi⟩
  have hcnt : ∀ U ∈ G, ∀ i, (U.filter (fun a => i ∈ g L₀ a)).card ≤ 4 := by
    intro U hU
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hU
    exact multiplicity hd Q ε h x w η hx hw (hs γ hγ)
  obtain ⟨H,hH,hb⟩ := Cluster.mixed_separate v (f L₀) adj G q (g L₀) wall 4 symm hv hq
    hG hb hsub hcnt X Y hY hXY
  refine ⟨H,hH,?_⟩
  have hi : Set.InjOn encode (S : Set Γ₀) :=
    (injective hd Q ε h p x w η hx hw).mono (fun γ hγ => hs γ hγ)
  have he : (∑ U ∈ G with ¬ Cluster.simple adj wall U, Cluster.down v (f L₀) H U) =
      ∑ γ ∈ S with ¬ Cluster.simple adj wall (encode γ),
        Chosen.discount L₀ H (fun δ => Cluster.wt v (encode δ)) γ := by
    unfold G
    rw [sum_filter,sum_image hi,sum_filter]
    refine sum_congr rfl fun γ hγ => ?_
    unfold Cluster.down Chosen.discount
    rw [site_time hd Q ε h p x w η hx hw (hs γ hγ),mul_comm]
  rw [he] at hb
  norm_num only [Nat.cast_ofNat] at hb
  exact hb

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
