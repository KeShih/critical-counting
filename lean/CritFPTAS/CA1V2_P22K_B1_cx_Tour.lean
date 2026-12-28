import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_B1_cx
import CritFPTAS.CA1V2_P22K_Rows_cx_Windows
import CritFPTAS.CA1V2_P22K_A2_1_cx_Cover
import CritFPTAS.CA1V2_P22K_A2_1_cx_Signs

/-!
# P22K B1. Summing descriptor costs and separating the cost of a covering tour

The window estimate of RowsCX applies to the same rate as the prefix
estimate. For the candidate price order it pays the entire descriptor
sum without an additional count. For the frozen order we only need counts
of long named tests. The walk can be priced separately from these tests.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open altKimi (Source)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

section Selected
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

theorem revised_paid (hR : 1 ≤ p.R) (s : Source L₀ p x) :
    4096 * ((D11.demands L₀ p x s.v s.recd).map fun z =>
      (ByPrice.spelling L₀ p x z.1).length).sum ≤ A2.CX.price s.recd :=
  le_trans (Nat.mul_le_mul_left _ (ByPrice.record_bits hR
    (le_trans (by decide : 2 ≤ 6) (le_max_left _ _)) (P7.delta_le hd Q ε h) s))
    (B2.RowsCX.windows_paid hd Q ε h hR s)

theorem frozen_paid (hR : 1 ≤ p.R) (s : Source L₀ p x) (hl : LongPrefixes s.v s.recd) :
    4096 * bits s.v s.recd ≤ A2.CX.price s.recd := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hr := rank_le_rows hR hg (prefixes_of_long hR hg (P7.delta_le hd Q ε h) hl)
  exact (Nat.mul_le_mul_left _ ((bits_bound s.v s.recd).trans
    (Nat.add_le_add (windows_le s.v s.recd) hr))).trans
      (B2.RowsCX.windows_paid hd Q ε h hR s)

end Selected

/-- All data other than the walk, constant overhead, and probe-dependent fields.
The detail cost at zero includes the three delimiters for the first site. -/
def fieldsCost (s : Source L p x) :=
  (s.recd.neg.toList.map fun a => 2 * (D10.signBits a.val.2).length + 4).sum +
    ((D11.baseReads L x s.v s.recd.parts).map fun a => 2 * a.2.length + 4).sum +
    detailCost s.recd 0

def Covered (s : Source L p x) :=
  ∃ C : Finset x.V, SCLevelsN1518.isConn x.P.GS C ∧
    A2.CX.route s.v s.recd ⊆ C ∧
    256 * C.card ≤ A2.CX.price s.recd

private theorem demands_le (s : Source L p x) :
    (D11.demands L p x s.v s.recd).length ≤ windowCost s.v s.recd := by
  apply le_trans _ (windows_le s.v s.recd)
  unfold windowBits
  generalize D11.demands L p x s.v s.recd = ds
  induction ds with
  | nil => simp
  | cons a ds ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have hb : 1 ≤ baseBits d a.1.radius := by unfold baseBits; split <;> omega
    omega

private theorem walk_le (s : Source L p x) (c : ℕ) (hc : 1 ≤ c) :
    let n := 4 * (c - 1)
    walkCost s.v s.recd n (detailCost s.recd n) ≤
      100 * c + 4 * fieldsCost s + 4 * s.charge + 20 * windowCost s.v s.recd := by
  have ht : (Dictionary.tailOf L p x s.v s.recd).length =
      s.charge + (D11.demands L p x s.v s.recd).length + 2 :=
    altKimi.tailOf_length s.v s.recd
  have hd (n : ℕ) : detailCost s.recd n = 3 * n + detailCost s.recd 0 := by
    unfold detailCost
    omega
  have he := demands_le s
  dsimp only [walkCost,fixedNames,fieldsCost]
  rw [ht,hd (4 * (c - 1))]
  omega

def OnSources (P : ∀ {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}, Source L p x → Prop) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
      ∀ s : Source (plan hd Q ε h) p x, Coded s → s.charge ≤ H p x → P s

def PieceCover := OnSources Covered
def PieceFields := OnSources (fun s => 16 * fieldsCost s ≤ A2.CX.price s.recd)

theorem tour_of_cover_fields (hc : PieceCover) (hf : PieceFields) : RowTour rate := by
  intro d m hd Q ε h p x hx s he hs
  obtain ⟨S,hS,hsub,hsize⟩ := hc hd Q ε h p x hx s he hs
  have hp := hf hd Q ε h p x hx s he hs
  refine ⟨S,hS,hsub,?_⟩
  have hpos : 1 ≤ S.card := card_pos.mpr hS.1
  have hw := walk_le s S.card hpos
  have hwin : 4096 * (windowCost s.v s.recd + allocation rate s) ≤ A2.CX.price s.recd :=
    B2.RowsCX.windows_paid hd Q ε h hx.1 s
  have hbudget : 4096 * s.charge ≤ A2.CX.price s.recd :=
    Nat.mul_le_mul_right _ (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (B2.RowsCX.contour_price hd Q ε h))
  dsimp only at hw ⊢
  omega

theorem pieceB1_of_cover_fields_long (hc : PieceCover) (hf : PieceFields) (hl : PieceLong) :
    B2.PieceB1 :=
  pieceB1_proof_cx (tour_of_cover_fields hc hf) hl


/-! ## Correction pads and connectedness

The correction sets can be arbitrarily far apart along the backbone.
Each needs just its own extended pad and the radius-two balls about it.
Record connectedness joins those tubes to the local covers for the parts.
Thus the new geometric hypothesis charges only the parts themselves.
-/

def PartsCovered (s : Source L p x) :=
  ∃ C : Finset x.V, A2.CX.LocalCovers x.P.GS
    (D11.footprints L p x s.v s.recd.parts ∅) C ∧
    256 * C.card ≤ L.charge * s.cost

def PieceParts := OnSources PartsCovered

theorem no_parts (s : Source L p x) (he : s.recd.parts = []) : PartsCovered s := by
  refine ⟨∅,?_,by simp⟩
  intro F hF
  simp [D11.footprints,he] at hF

theorem merged (s : Source L p x) {C : Finset x.V}
    (hc : A2.CX.LocalCovers x.P.GS (D11.footprints L p x s.v s.recd.parts ∅) C) :
    A2.CX.LocalCovers x.P.GS (D11.footprints L p x s.v s.recd.parts s.recd.neg)
      (C ∪ A2.CX.patches s.v s.recd) := by
  intro F hF
  rcases List.mem_append.mp hF with hh | hh
  · obtain ⟨S,hs,hconn,hsub⟩ := hc F (List.mem_append_left _ hh)
    exact ⟨S,hs.trans subset_union_left,hconn,hsub⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
  have hm := mem_toList.mp ha
  refine ⟨A2.CX.patch s.v a,?_,A2.CX.patch_conn s.live s.mem hm,A2.CX.patch_sub _ _⟩
  exact fun v hv => mem_union_right _ (mem_biUnion.mpr ⟨a,hm,hv⟩)

section Patches
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "A" => (D0.margin hd ε + 1)
local notation "P" => (D0.lengthPrice hd ε + 1)
local notation "D" => ((d+2)^2)

theorem patches_paid (s : Source L₀ p x) :
    256 * (A2.CX.patches s.v s.recd).card ≤ (L₀).charge * s.signCost := by
  have hg := (B2.RowsCX.small_parameters hd Q ε h).2.2.2.2.2.1
  have hb : 256 * (2 * (L₀).block.g + 20) * D ≤ (L₀).charge := by
    calc
      _ ≤ 256 * (4 * P) * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 1024 * D * P := by ring
      _ ≤ (4096 * 8192) * D * A * P := by
        apply Nat.mul_le_mul_right
        exact (Nat.mul_le_mul_right D (by decide : 1024 ≤ 4096 * 8192)).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      _ = 4096 * (8192 * D * A * P) := by ring
      _ ≤ _ := B2.RowsCX.contour_price hd Q ε h
  refine (Nat.mul_le_mul_left _ (A2.CX.patches_card s.live s.mem)).trans ?_
  change 256 * ((2 * (L₀).block.g + 20) * s.signCost * D) ≤ _
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right s.signCost hb)

theorem cover_of_parts (hR : 1 ≤ p.R) (s : Source L₀ p x) (hp : PartsCovered s) : Covered s := by
  obtain ⟨C,hc,hsize⟩ := hp
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨z,hz⟩ := Contour.record_nonempty p x L₀ s.v (by omega) s.live s.recd s.mem
  have hm := Dictionary.required_marks L₀ p x s.v s.recd hz
  obtain ⟨S,hs,hS,hsub⟩ := A2.CX.glue (Contour.record_data p x L₀ s.v s.recd s.mem).2.2
    (merged s hc) hm
  refine ⟨S,hS,by rw [A2.CX.route_eq_marks hR hg s.live s.mem]; exact hsub,?_⟩
  refine (Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le _ _))).trans ?_
  change 256 * _ ≤ (L₀).charge * (s.cost + s.signCost)
  rw [Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add hsize (patches_paid hd Q ε h s)

end Patches

theorem cover_of_part_footprints (hp : PieceParts) : PieceCover := by
  intro d m hd Q ε h p x hx s he hs
  exact cover_of_parts hd Q ε h hx.1 s (hp hd Q ε h p x hx s he hs)

theorem pieceB1_of_parts_fields_long (hp : PieceParts) (hf : PieceFields) (hl : PieceLong) :
    B2.PieceB1 :=
  pieceB1_of_cover_fields_long (cover_of_part_footprints hp) hf hl

end CritFPTAS.CA1V2J.P22.K.B1.CX
end
