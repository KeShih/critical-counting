import CritFPTAS.CA1V2_P16K3_ReqRolePay
import CritFPTAS.CA1V2_P16K3_ReqRoleBranch
import CritFPTAS.CA1V2_P16K3_ReqLandRole
import CritFPTAS.CA1V2_P16K3_ReqRoleSize

/-! The column, the orbit and the wall calculation can all use the
same representative on each vertex of the active graph. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open altAgy altAgy.W2 P16K2Skeptic.DartCX Principal.Mixed ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {d m t : ℕ}

/-- Actual blocks are closed subsets of an encoding. -/
theorem block_real (A : Finset (CanonComp d t)) {B : Finset (Atom d t)}
    (hB : B ∈ Cluster.blocks adj (A.image encode)) :
    ∃ γ ∈ A, Cluster.Closed adj (encode γ) B ∧ Cluster.Linked adj B := by
  obtain ⟨S,hS,hb⟩ := mem_biUnion.mp hB
  obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hS
  exact ⟨γ,hγ,(mem_filter.mp hb).2⟩

section Support
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (ν : ℂ) (H : Fin (x.t+1) → ℝ)
  (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "A₀" => (Trim.activeSet hd Q ε h p x w η a ν H)
local notation "G₀" => (Cluster.blocks adj (Finset.image encode A₀))
local notation "W₀" => (partW hd Q ε h p x w η a ν H)

theorem actual_blocks (B) (hB : B ∈ G₀) :
    ∃ γ, ReqSelf.goodSelf hd Q ε h p x w η γ ∧ B ⊆ encode γ := by
  obtain ⟨γ,hγ,hc,_⟩ := block_real A₀ hB
  exact ⟨γ,(active_data hd Q ε h p x w η a ν H hγ).1,hc.1⟩

variable (price : Part d x.t → Atom d x.t → ℝ) (v : Atom d x.t → ℝ)
include hx hw in
theorem representatives (hv : Envelope L₀ p x w W₀ price v)
    (z : Atom d x.t) (hz : z ∈ verts G₀) :
    ∃ I, Eligible L₀ p x w W₀ I z ∧ v z = price I z := by
  obtain ⟨B,hB,hz⟩ := mem_biUnion.mp hz
  obtain ⟨γ,hγ,hc,_⟩ := block_real A₀ hB
  exact hv.attains z (active_eligible hd Q ε h p x w η a ν H hx hw hγ (hc.1 hz))
end Support


section Representatives
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
  (W : CanonPart d x.t → ℝ) (G : Finset (Finset (Atom d x.t)))
  (v : Atom d x.t → ℝ)
  (wallFee : CanonPart d x.t → ℝ) (freeFee : Part d x.t → Atom d x.t → ℝ)
  (σ : ℝ)
local notation "M₀" => (canonPart L p)
local notation "D₀" => (verts G)

def LocalQuotes : Prop :=
  ∀ z ∈ D₀, ∃ I, Eligible L p x w W I z ∧ v z =
    if I.recd.base.tkind = .wall then
      wallFee (M₀ I) / Real.exp (σ * ((I.recd.base.term.span + I.recd.base.Gst + 1 : ℕ) : ℝ))
    else freeFee I z

theorem representatives_free
    (h : LocalQuotes L p x w W G v wallFee freeFee σ) :
    ∀ z ∈ D₀, ∃ I, Eligible L p x w W I z ∧ (z.row ≠ none → v z = freeFee I z) := by
  intro z hz
  obtain ⟨I,hI,he⟩ := h z hz
  refine ⟨I,hI,fun hn => he.trans (if_neg ?_)⟩
  obtain ⟨⟨c,hc,hi⟩,_,ha⟩ := hI
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  exact mt (row_empty hdec hi ha).mpr hn


theorem representatives_wall
    (h : LocalQuotes L p x w W G v wallFee freeFee σ)
    {z : Atom d x.t} (hz : z ∈ D₀) (hn : z.row = none) :
    ∃ u : CanonPart d x.t, primary u = z ∧
      (∃ c ∈ D8.placements L p x w, ∃ I ∈ c, M₀ I = u ∧ I.recd.base.tkind = .wall) ∧
      v z * Real.exp (σ * receiverSize z) = wallFee u := by
  obtain ⟨I,⟨⟨c,hc,hi⟩,_,ha⟩,he⟩ := h z hz
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  have ht := (row_empty hdec hi ha).mp hn
  have hp : primary (M₀ I) = z := by
    rcases mem_atoms.mp ha with rfl | ⟨q,_,rfl⟩
    · rfl
    · contradiction
  refine ⟨M₀ I,hp,⟨c,hc,I,hi,rfl,ht⟩,?_⟩
  have hs : receiverSize z = I.recd.base.term.span + I.recd.base.Gst + 1 := by
    simp only [receiverSize,hn,Option.map_none,Option.getD_none,add_zero]
    rw [← hp,ReqLand.primary_width hdec hi]
    change 1 + I.recd.base.term.span + I.recd.base.Gst = _
    omega
  rw [he,if_pos ht,hs,div_mul_cancel₀ _ (Real.exp_pos _).ne']


theorem wall_charge
    (h : LocalQuotes L p x w W G v wallFee freeFee σ)
    (Y : ℝ) (hY : 0 ≤ Y)
    (hsum : ∀ (A : Finset (Atom d x.t)) (u : Atom d x.t → CanonPart d x.t),
      Set.InjOn (fun z => primary (u z)) (A : Set (Atom d x.t)) →
      (∀ z ∈ A, ∃ c ∈ D8.placements L p x w, ∃ I ∈ c,
        M₀ I = u z ∧ I.recd.base.tkind = .wall) →
      (∑ z ∈ A, wallFee (u z)) ≤ Y) :
    walls G v (fun z => σ * receiverSize z) ≤ Y := by
  let A := (verts G).filter fun z => z.row = none
  have hm (z) (hz : z ∈ A) := representatives_wall L p x w W G v wallFee freeFee σ h
    (mem_filter.mp hz).1 (mem_filter.mp hz).2
  change (∑ z ∈ A, v z * Real.exp (σ * receiverSize z)) ≤ Y
  rcases A.eq_empty_or_nonempty with he|⟨b,hb⟩
  · rwa [he,sum_empty]
  let u (z : Atom d x.t) := if hz : z ∈ A then (hm z hz).choose else (hm b hb).choose
  have he (z) (hz : z ∈ A) : u z = (hm z hz).choose := dif_pos hz
  have hp (z) (hz : z ∈ A) : primary (u z) = z := by
    rw [he z hz]
    exact (hm z hz).choose_spec.1
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (hsum A u ?_ ?_)
  · intro z hz
    rw [he z hz]
    exact (hm z hz).choose_spec.2.2
  · intro z hz y hy hz'
    exact (hp z hz).symm.trans (hz'.trans (hp y hy))
  · intro z hz
    rw [he z hz]
    exact (hm z hz).choose_spec.2.1

end Representatives
end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
