import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_B1_cx_Tour
import CritFPTAS.CA1V2_P22K_A2_1_cx_Ranks

/-!
# P22K B1. Charging rank excess on the selected schedule

Only the excess of the frozen spelling over its allowance needs a global
bound. In particular a late descriptor on an unselected record, or a
single expensive descriptor compensated by other cheap ones, need not
satisfy a row bound. We show both a necessary and a sufficient inequality
for the very same quantity. The sufficient direction assumes the
geometric cover and the fixed field bound.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open altKimi (Source Receipt)
open private B1.CX.name_cost from CritFPTAS.CA1V2_P22K_B1_cx
open private B1.CX.walk_le from CritFPTAS.CA1V2_P22K_B1_cx_Tour

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

def excess (s : Source L p x) :=
  bits s.v s.recd - A2.CX.price s.recd / 4096

section
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "A" => (D0.margin hd ε + 1)
local notation "P" => (D0.lengthPrice hd ε + 1)
local notation "D" => ((d+2)^2)

-- RowsCX.contour_price with three further powers of two reserved for
-- the estimate of the short realizations in A2.CX.bits_le.
private theorem reserve : 32768 * (8192 * D * A * P) ≤ (L₀).charge := by
  let K := D0.layout hd ε
  have hlast : 36 ≤ K.Blast := by
    change 36 ≤ D0.last d (D0.small hd ε)
    unfold D0.last Probe2Layout.Blast D0.len
    omega
  have hk : 1048576 ≤ K.Dstar d := by
    change 1048576 ≤ d ^ (3 * K.Blast + 3)
    exact le_trans (by decide : 1048576 ≤ 2^20)
      ((Nat.pow_le_pow_left hd 20).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hs : 4194304 * D ≤ (d+2) * (D0.roles d + 1) * K.Dstar d + 1 := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_left (d+2)
      (show 4 * (d+2) ≤ D0.roles d + 1 from Nat.le_succ _)) hk
    exact le_trans (by ring_nf; exact le_rfl) (hh.trans (Nat.le_succ _))
  have hr : 2 * A ≤ D0.radius hd ε + 1 :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_succ _)
  have hp : P ≤ P * (K.Caux + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have e1 := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hr hs)).trans (Nat.le_succ _)
  have e2 := (Nat.mul_le_mul_left 2 hp).trans (Nat.le_succ _)
  exact le_trans (by ring_nf; exact le_rfl)
    ((Nat.mul_le_mul (Nat.mul_le_mul_left 8 e1) e2).trans (Nat.le_succ _))

theorem excess_le (hR : 1 ≤ p.R) (s : Source L₀ p x) :
    excess s ≤ A2.CX.longCost s.v s.recd := by
  have hb := B2.RowsCX.window_price hd Q ε h hR s
  have hc := Nat.mul_le_mul_right s.charge (reserve hd Q ε h)
  rw [Nat.mul_assoc 32768] at hc
  have hw : 32768 * windowCost s.v s.recd ≤ A2.CX.price s.recd :=
    (Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans hb)).trans hc
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have he := A2.CX.bits_le hR hg (P7.delta_le hd Q ε h) s.v s.recd
  unfold excess
  omega

theorem excess_zero (hR : 1 ≤ p.R) (s : Source L₀ p x) (hl : LongPrefixes s.v s.recd) :
    excess s = 0 := by
  have hh := frozen_paid hd Q ε h hR s hl
  unfold excess
  omega

-- Use the actual walk even if the descriptor payload exceeds the local
-- allowance. The walk itself fits in the public cutoff.
private theorem receipt_le_excess (hx : OK (L₀).K ε p x) (s : Source L₀ p x)
    (hc : Coded s) (hret : s.charge ≤ H p x)
    (hcov : Covered s) (hf : 16 * fieldsCost s ≤ A2.CX.price s.recd) :
    4 * receiptCost s ≤ 3 * ((L₀).charge * s.charge) + 1376 * excess s := by
  obtain ⟨C,hconn,hsub,hsize⟩ := hcov
  have hg : 1 ≤ (L₀).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  have hcut : A2.CX.price s.recd ≤ cutL p.CQ x.n x.s :=
    (Nat.mul_le_mul_left (L₀).charge hret).trans (altKimi.depth_le_public hd Q h p x hx)
  have hw := B1.CX.walk_le s C.card (card_pos.mpr hconn.1)
  have hwin : 4096 * (windowCost s.v s.recd + allocation rate s) ≤ A2.CX.price s.recd :=
    B2.RowsCX.windows_paid hd Q ε h hx.1 s
  have hbudget : 4096 * s.charge ≤ A2.CX.price s.recd :=
    Nat.mul_le_mul_right _ (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (B2.RowsCX.contour_price hd Q ε h))
  have hbill : receiptCost s ≤
      walkCost s.v s.recd (4*(C.card-1)) (detailCost s.recd (4*(C.card-1))) +
        344 * bits s.v s.recd := by
    obtain ⟨c,hc,_⟩ := hc
    let z := D6.vertex x s.v (D11.issuer x s.v (A2.CX.need s.v s.recd))
    have hu : z ∈ A2.CX.need s.v s.recd :=
      (Contour.issuer_mem x s.v s.live _ (Contour.required_sub p x L₀ s.v _ _)
        (Contour.record_nonempty p x L₀ s.v hg s.live s.recd s.mem)).2
    have hz : z ∈ C := hsub (mem_union_left _ (mem_union_left _ hu))
    obtain ⟨b,hwalk,hl⟩ := A2.CX.tour (p := p) z _ _ hconn hz hsub (by omega)
    obtain ⟨b',hb',hlen⟩ := B1.recordCode_length_le_linear s.v s.recd hc
    have eq : b = b' := Option.some.inj (hwalk.symm.trans hb')
    subst b'
    have hsum := details_le s.v s.recd (n := 4*(C.card-1))
      (AH.decode x.P z b).dedup (List.nodup_dedup _) <|
        (List.dedup_sublist _).length_le.trans ((AH.decode_length_le _ _ _).trans (Nat.succ_le_succ hl))
    rw [B1.CX.name_cost] at hlen
    simp only [receiptCost,walkCost,Source.codeLength,hc,Option.map_some,Option.getD_some]
    dsimp only [z,A2.CX.need] at hsum
    omega
  change 4 * receiptCost s ≤ 3 * A2.CX.price s.recd + 1376 * excess s
  unfold excess
  dsimp only at hw
  omega
end

/-- Keep exactly the source witnesses that prove both accounting
identities, so the upper and lower estimates count the same records. -/
structure Selected (es : List (Run.Event L p x)) (σ : Run.Event L p x → List (Source L p x)) :
    Prop where
  receipt : ∀ a ∈ es, Receipt (σ a) a.term
  bill : ∀ a ∈ es, eventBill a = ((σ a).map receiptCost).sum
  length : ∀ a ∈ es, rcdLength a = ((σ a).map Source.codeLength).sum
  coded : ∀ a ∈ es, ∀ s ∈ σ a, Coded s

theorem selected {Q : Quadrature d m} {w : Word d x.t} {ρ : Fin x.t → Fin m}
    {u : Trace.Base L p x} {es : List (Run.Event L p x)}
    (hg : 1 ≤ L.block.g) (he : es ∈ Run.schedules Q L p x w ρ u) :
    ∃ σ, Selected es σ := by
  classical
  have h (a) (ha : a ∈ es) := bill_sources Q w ρ u hg a (B2.mem_product_mem he a ha)
  choose! σ hσ hbill hlen hcode using h
  exact ⟨σ,hσ,hbill,hlen,hcode⟩

private theorem flatten_sum {α β : Type} (l : List α) (σ : α → List β) (g : β → ℕ) :
    ((l.flatMap σ).map g).sum = (l.map fun a => ((σ a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem selected_lower {es : List (Run.Event L p x)}
    {σ : Run.Event L p x → List (Source L p x)} (hσ : Selected es σ) :
    4 * ((es.flatMap σ).map excess).sum ≤ (es.map Run.Event.length).sum := by
  rw [flatten_sum,← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro a ha
  have h : rcdLength a ≤ a.length := by unfold rcdLength; split <;> omega
  refine le_trans ?_ h
  rw [hσ.length a ha,← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro s hs
  obtain ⟨c,hc,_⟩ := hσ.coded a ha s hs
  have hb := bits_le_code s.v s.recd hc
  simp only [excess,Source.codeLength,hc,Option.map_some,Option.getD_some]
  omega

/-- The bound is on the total excess, with multiplicity, over the
records of a single surviving schedule. -/
def PieceExcess (k : ℕ) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (T : D11.Signs (plan hd Q ε h) p x),
      T ⊆ chosen (plan hd Q ε h) p x w univ →
      D11.signCost (plan hd Q ε h) p x T ≤ H p x →
      (T : Set (D7.SignAddr (plan hd Q ε h) p x)).Pairwise
        (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
    ∀ es ∈ Run.schedules Q (plan hd Q ε h) p x w ρ u,
      Run.survives es T → (∀ a ∈ es, a.Valid) →
      Run.cells es (D11.blank (plan hd Q ε h) p x) ≠ 0 →
      AH.setE1 (es.map fun a => a.term.pol).prod ∉
        rd5i_I (H p x - D11.signCost (plan hd Q ε h) p x T) →
      ∀ σ, Selected es σ →
        k * ((es.flatMap σ).map excess).sum ≤ depth (plan hd Q ε h) p x

theorem excess_necessary (hB : B2.PieceB1) : PieceExcess 4 := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hT hj es he hv hval hc hi σ hσ
  exact (selected_lower hσ).trans (hB hd Q ε h p x hx w hw ρ u T hs hT hj es he hv hval hc hi)

theorem excess_of_long (hl : PieceLong) (k : ℕ) : PieceExcess k := by
  intro d m hd Q ε h p x hx w hw ρ u T _ hT _ es _ hv _ _ hi σ hσ
  have hsum := altKimi.source_charge_le σ es T hσ.receipt hv hi hT
  have hz : ((es.flatMap σ).map excess).sum = 0 := by
    apply List.sum_eq_zero
    intro i hm
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    have hb := (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f := Source.charge) hs)).trans hsum
    obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp hs
    exact excess_zero hd Q ε h hx.1 s (hl hd Q ε h p x hx s (hσ.coded a ha s hs) hb)
  rw [hz,Nat.mul_zero]
  exact Nat.zero_le _

theorem pieceB1_of_excess (hp : PieceParts) (hf : PieceFields) (hxtra : PieceExcess 1376) :
    B2.PieceB1 := by
  intro d m hd Q ε h p x hx w hw ρ u T hch hT hj es he hs hv hc hi
  let L := plan hd Q ε h
  have hg : 1 ≤ L.block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  obtain ⟨σ,hσ⟩ := selected hg he
  have hr := hxtra hd Q ε h p x hx w hw ρ u T hch hT hj es he hs hv hc hi σ hσ
  have hsum := altKimi.source_charge_le σ es T hσ.receipt hs hi hT
  have heq : (es.map eventBill).sum = ((es.flatMap σ).map receiptCost).sum := by
    rw [flatten_sum,List.map_congr_left hσ.bill]
  refine (lengths_le_bill Q w ρ u hd hg hw he hs hc).trans ?_
  rw [heq]
  have hb : 4 * ((es.flatMap σ).map receiptCost).sum ≤
      3 * (L.charge * ((es.flatMap σ).map Source.charge).sum) +
        1376 * ((es.flatMap σ).map excess).sum := by
    simp only [← List.sum_map_mul_left,← List.sum_map_add]
    apply List.sum_le_sum
    intro s hmem
    have hret := (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f := Source.charge) hmem)).trans hsum
    obtain ⟨a,ha,hmem⟩ := List.mem_flatMap.mp hmem
    have hcode := hσ.coded a ha s hmem
    exact receipt_le_excess hd Q ε h hx s hcode hret
      (cover_of_part_footprints hp hd Q ε h p x hx s hcode hret)
      (hf hd Q ε h p x hx s hcode hret)
  have hcharge : L.charge * ((es.flatMap σ).map Source.charge).sum ≤ depth L p x :=
    Nat.mul_le_mul_left _ hsum
  change _ ≤ depth L p x at hr ⊢
  omega

end CritFPTAS.CA1V2J.P22.K.B1.CX
end
