import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_B1_cx_Closure
import CritFPTAS.CA1V2_P22K_A2_1_cx_Price

/-!
# P22K B1. An encoder parameter for the entire record bill

The walk visits the same sites for every spelling. Encode the common
frame with empty descriptors, then restore the payloads using the exact
length identity. The resulting bound pays for the actual code together
with three auxiliary charges of 112 per descriptor bit. There is no
premise that a retained record already has an in-budget code.

`full_byPrice` proves this condition for the minimum-price order.
`pieceB1_of_full` uses the spelling in force in the frozen dictionary.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX.Encoder
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SCLevelsN1518
open altKimi (Source)
open A2.CX.Spell (encode center total)
open private A2.CX.Spell.at_walk A2.CX.Spell.locations A2.CX.Spell.stripped_cost
  from CritFPTAS.CA1V2_P22K_A2_1_cx_Price
open private B1.CX.walk_le from CritFPTAS.CA1V2_P22K_B1_cx_Tour
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

def payload (sp : Spelling) (s : Source L p x) : ℕ :=
  ((D11.demands L p x s.v s.recd).map fun z => (sp L p x z.1).length).sum

def Filled (sp : Spelling) (s : Source L p x) : Prop :=
  ∃ c, encode s.v s.recd (sp L p x) = some c ∧
    c.length + 336 * payload sp s ≤ A2.CX.price s.recd

def Full (sp : Spelling) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ s : Source (plan hd Q ε h) p x, s.charge ≤ H p x → Filled sp s

private theorem empty_length (s : Source L p x) {b : D10.Code d} {n : ℕ}
    (hb : D11.planWalk p x (center s.v s.recd) (A2.CX.route s.v s.recd) = some b)
    (hl : b.length ≤ n) :
    ∃ e, encode s.v s.recd (fun _ => []) = some e ∧
      e.length ≤ walkCost s.v s.recd n (detailCost s.recd n) := by
  obtain ⟨e,he⟩ := A2.CX.Spell.at_walk s.v s.recd (fun _ => []) hb
  refine ⟨e,he,?_⟩
  unfold encode at he
  obtain ⟨c,hc,hc'⟩ := B1.frame_length_le_linear p x (center s.v s.recd) he
  rw [A2.CX.Spell.locations] at hc
  have heq := Option.some.inj (hc.symm.trans hb)
  subst c
  rw [A2.CX.Spell.stripped_cost] at hc'
  have ht := details_le s.v s.recd (n := n)
    (AH.decode x.P (center s.v s.recd) b).dedup (List.nodup_dedup _) <|
      (List.dedup_sublist _).length_le.trans ((AH.decode_length_le _ _ _).trans (Nat.succ_le_succ hl))
  unfold walkCost
  omega

private theorem add_allowance {base walk extra bits cap actual : ℕ}
    (he : base ≤ walk) (hc : actual = base + extra) (hs : extra ≤ 8 * bits)
    (hp : walk + 344 * bits ≤ cap) : actual + 336 * bits ≤ cap := by
  omega

private theorem fill (sp : Spelling) (s : Source L p x)
    {b : D10.Code d} {n : ℕ}
    (hb : D11.planWalk p x (center s.v s.recd) (A2.CX.route s.v s.recd) = some b)
    (hl : b.length ≤ n)
    (hp : walkCost s.v s.recd n (detailCost s.recd n) + 344 * payload sp s ≤ A2.CX.price s.recd) :
    Filled sp s := by
  obtain ⟨e,he,he'⟩ := empty_length s hb hl
  obtain ⟨c,hc⟩ := A2.CX.Spell.at_walk s.v s.recd (sp L p x) hb
  refine ⟨c,hc,?_⟩
  have hlen := A2.CX.Spell.exact_length s.v s.recd (sp L p x) he hc
  have hs : total s.v s.recd (sp L p x) ≤ 8 * payload sp s := by
    rw [payload,← List.sum_map_mul_left]
    exact List.sum_le_sum fun z _ => A2.CX.Spell.surcharge_le x (center s.v s.recd) _
  exact add_allowance he' hlen hs hp

section
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

open Branches in
theorem cover (hR : 1 ≤ p.R) (s : Source L₀ p x) : Covered s := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  apply cover_of_parts hd Q ε h hR s
  apply parts_of_skeleton hd Q ε h hR s
  refine ⟨_,cloud_paid hd Q ε h hR s.mem,?_⟩
  intro I hi
  let b : Issuer s.v s.recd I := ⟨hR,hg,s.live,s.mem,hi⟩
  exact ⟨zone s.v s.recd I,compOf_subset _ _ _,b.connected,b.supports b.landings b.declared⟩

theorem filled_of_payload (sp : Spelling) (hx : OK (L₀).K ε p x)
    (s : Source L₀ p x) (hs : s.charge ≤ H p x)
    (hp : 4096 * payload sp s ≤ A2.CX.price s.recd) : Filled sp s := by
  obtain ⟨C,hconn,hsub,hsize⟩ := cover hd Q ε h hx.1 s
  have hg : 1 ≤ (L₀).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  have hcut : A2.CX.price s.recd ≤ cutL p.CQ x.n x.s :=
    (Nat.mul_le_mul_left (L₀).charge hs).trans (altKimi.depth_le_public hd Q h p x hx)
  have hu : center s.v s.recd ∈ A2.CX.need s.v s.recd :=
    (Contour.issuer_mem x s.v s.live _ (Contour.required_sub p x L₀ s.v _ _)
      (Contour.record_nonempty p x L₀ s.v hg s.live s.recd s.mem)).2
  have hz : center s.v s.recd ∈ C := hsub (mem_union_left _ (mem_union_left _ hu))
  obtain ⟨b,hb,hl⟩ := A2.CX.tour (p := p) _ _ _ hconn hz hsub (by omega)
  refine fill sp s hb hl ?_
  have hw := B1.CX.walk_le s C.card (card_pos.mpr hconn.1)
  have hf := Fields.record_fields hd Q ε h hx.1 s
  have hwin : 4096 * (windowCost s.v s.recd + allocation rate s) ≤ A2.CX.price s.recd :=
    B2.RowsCX.windows_paid hd Q ε h hx.1 s
  have hb' : 4096 * s.charge ≤ A2.CX.price s.recd :=
    Nat.mul_le_mul_right _ (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (B2.RowsCX.contour_price hd Q ε h))
  dsimp only at hw
  omega

end

theorem full_byPrice : Full ByPrice.spelling := by
  intro d m hd Q ε h p x hx s hs
  exact filled_of_payload hd Q ε h _ hx s hs (revised_paid hd Q ε h hx.1 s)

theorem pieceB1_of_full (hf : Full D11.spelling) : B2.PieceB1 := by
  apply pieceB1_of_local
  intro d m hd Q ε h p x hx s _ hs
  obtain ⟨c,hc,hb⟩ := hf hd Q ε h p x hx s hs
  rw [A2.CX.Spell.frozen] at hc
  simp only [receiptCost,Source.codeLength,hc,Option.map_some,Option.getD_some]
  exact hb

/-- The list may contain repeated sources and may use different live
words for different records. -/
theorem list_bound {sp : Spelling} (hf : Full sp) (hd : 2 ≤ d)
    (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (hx : OK (plan hd Q ε h).K ε p x)
    (ss : List (Source (plan hd Q ε h) p x))
    (hs : (ss.map Source.charge).sum ≤ H p x) :
    ∃ codes : List (D10.Code d),
      List.Forall₂ (fun s c =>
        encode s.v s.recd (sp (plan hd Q ε h) p x) = some c) ss codes ∧
      (codes.map List.length).sum + 336 * (ss.map (payload sp)).sum ≤ depth (plan hd Q ε h) p x := by
  let L := plan hd Q ε h
  have aux (l : List (Source L p x)) (hl : (l.map Source.charge).sum ≤ H p x) :
      ∃ cs : List (D10.Code d),
        List.Forall₂ (fun s c => encode s.v s.recd (sp L p x) = some c) l cs ∧
        (cs.map List.length).sum + 336 * (l.map (payload sp)).sum ≤ L.charge * (l.map Source.charge).sum := by
    induction l with
    | nil => exact ⟨[],.nil,by simp⟩
    | cons s l ih =>
      rw [List.map_cons,List.sum_cons] at hl
      obtain ⟨c,hc,hb⟩ := hf hd Q ε h p x hx s ((Nat.le_add_right _ _).trans hl)
      obtain ⟨cs,hcs,hcs'⟩ := ih ((Nat.le_add_left _ _).trans hl)
      refine ⟨c::cs,.cons hc hcs,?_⟩
      change c.length + 336 * payload sp s ≤ L.charge * s.charge at hb
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      omega
  obtain ⟨cs,hcs,hb⟩ := aux ss hs
  exact ⟨cs,hcs,hb.trans (Nat.mul_le_mul_left _ hs)⟩

theorem revised_schedule (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (hx : OK (plan hd Q ε h).K ε p x) (ss : List (Source (plan hd Q ε h) p x))
    (hs : (ss.map Source.charge).sum ≤ H p x) :
    ∃ codes : List (D10.Code d),
      List.Forall₂ (fun s c =>
        encode s.v s.recd (ByPrice.spelling (plan hd Q ε h) p x) = some c) ss codes ∧
      (codes.map List.length).sum + 336 * (ss.map (payload ByPrice.spelling)).sum ≤
        depth (plan hd Q ε h) p x :=
  list_bound full_byPrice hd Q ε h hx ss hs

end CritFPTAS.CA1V2J.P22.K.B1.CX.Encoder
end
