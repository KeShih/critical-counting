import CritFPTAS.CA1V2_P16K3_ReqMatRadius
import CritFPTAS.CA1V2_P16K3_ReqMatColumns
import CritFPTAS.CA1V2_P16K3_ReqDarkReal
import CritFPTAS.CA1V2_P16K3_ReqDarkHomePaid
import CritFPTAS.CA1V2_P16K3_ReqDarkOrdinary
import CritFPTAS.CA1V2_P16K3_ReqDarkRates

/-! Matrix attachments at their actual attaining prices.
The finite row carrier only needs vertices in the selected family. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ConcreteD
open P16K2Skeptic.DartCX ArrowForest ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (G : Finset (CanonPart d x.t))
  (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  (hs : SampleGood hd Q ε h p x η)
local notation "L₀" => (plan hd Q ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α₀)
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "Q₀" => (ReqRole.quote hd Q ε h p x w η a v)
local notation "OK₀" => (PlacedRoot hd Q ε h p x w η a v α₀ G)
variable (V : ReqRole.Atom d x.t → ℝ)
  (hV : ReqRole.Envelope (plan hd Q ε h) p x w
    (partW hd Q ε h p x w η a v (ReqStop.charge hd Q ε h p x w η (D0.Link.alpha hd ε h)))
    (ReqRole.quote hd Q ε h p x w η a v) V)
local notation "C₀" => (ReqRole.removeTilt L₀ σ₀ V)
local notation "Y₀" => (ReqRole.Atom d x.t)
local notation "A₀" => (fun y : Y₀ => σ₀ * (receiverSize y : ℝ))
include hx hw hs hV

theorem matrix_rings_quoted
    (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)
    (hz : ∀ γ ∈ S, OK₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ (z γ).row.1.ch = .mat)
    (hc : ∀ γ ∈ S, Cluster.Linked adj (encode γ)) :
    MatrixRings hd Q ε h p x w C₀ A₀ S z 1 := by
  let D := S.biUnion encode
  obtain ⟨f,hf⟩ := hV.select (z ∅).home
  have he (y) (hy : y ∈ D) : Eligible L₀ p x w W₀ (f y) y ∧ V y = Q₀ (f y) y := by
    obtain ⟨γ,hγ,hγy⟩ := mem_biUnion.mp hy
    obtain ⟨u,hu,hyu⟩ := mem_biUnion.mp hγy
    have hb := hz γ hγ
    obtain ⟨c,hc,hp⟩ := hb.placed
    refine hf y ⟨(z γ).part u,⟨c,hc,hp u hu⟩,?_,?_⟩
    · rw [hb.canon u hu]
      exact hb.pos u hu
    · rw [hb.canon u hu]
      exact hyu
  have hcol := MatTail.columns_removeTilt hd Q ε h p x w η a v hx hw hs he
    (A := A₀) (fun _ _ => le_rfl)
  let U := Mode.Pool.rows D
  have hU : ∀ q ∈ U, q.1.pos < x.t :=
    MatTail.rows_lt hd Q ε h p x w η a v hx hw (fun y hy => (he y hy).1)
  have hY : ∀ y ∈ D, ∀ q, y.row = some q → ReqRole.core q ∈ U :=
    fun y hy q hq => Mode.Pool.mem_rows.mpr ⟨y,hy,q,hq,rfl⟩
  refine matrix_rings_from_tails hd Q ε h p x w η a v G hx hw D C₀ A₀ S z hz hj hc
    (fun γ hγ _ hy => mem_biUnion.mpr ⟨γ,hγ,hy⟩) U hY ?_
  intro q
  have ht : 1 ≤ x.t := Nat.zero_lt_of_lt (hU q.val q.property)
  obtain ⟨hD,hsmall⟩ := MatTail.radius hd ε h
  exact MatTail.bounded hd Q ε h p x w η a hx hw hcol
    (ReqFine.rates_ready hd ε h) rfl (D0.tube_pos hd ε h).le (ReqFine.C0_nn hd ε h)
    hD ht hU (fun _ hu => Mode.Pool.fixed hu) hY hsmall (q₀ := q)

local notation "X₀" => (Trim.activeSet hd Q ε h p x w η a v H₀)
local notation "G₀" => (Cluster.blocks adj (Finset.image encode X₀))

theorem matrix_paid (hload : incoming G₀ V A₀)
    (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)
    (hS : S ⊆ (X₀).filter solo) (hz : ∀ γ ∈ S, OK₀ γ (z γ)) :
    MatBudget hd Q ε h p x w η a α₀ (matrices x S z) z
      (1 * gradesPrice hd ε h * D0.tube hd ε h) := by
  obtain ⟨hn,hl,hc,hdm,hr,hA⟩ := ordinary_data L₀ σ₀
    (div_nonneg (D0.small_pos hd h).le (by norm_num)) X₀ S V hV.nn hload hS
  refine matrix_by_rings hd Q ε h p x w η a v G hx hw (verts G₀) (inbound G₀)
    C₀ A₀ S z hn hl hz hc hdm hr ?_ hA hs (tube_le_grades hd ε h) zero_le_one ?_
  · exact fun γ hγ u hu _ =>
      point_paid hd Q ε h p x w η a v G hx hw hs V hV (hz γ hγ) u hu
  · exact matrix_rings_quoted hd Q ε h p x w η a v G hx hw hs V hV (matrices x S z) z
      (fun γ hy => hz γ (mem_filter.mp hy).1) (fun _ hy => (mem_filter.mp hy).2)
      (fun γ hy => hc γ (mem_filter.mp hy).1)

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
