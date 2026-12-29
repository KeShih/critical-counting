import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Cutoff

/-!
# Exact charge of the descriptor spellings

Keep the record, its walk, its name positions and all multiplicities fixed.
Erasing just the spellings gives a common base code. The remaining length
is a sum over individual probes, including the two unary lengths and the
actual cost of each bit at the issuer. This makes the remaining inequality
independent of any decoding or certificate argument.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX.Spell
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Code)
open B1.CX (walkCost detailCost)
open private B1.walk_spec from CritFPTAS.CA1V2_P22K_B1
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {w : Word d x.t} {r : D11.Record L p x} {s : Code d}

section Encoding
variable (x) (u : x.V)

/-- Each bit occupies its own bounce and one unary length bit. -/
def fee (bs : D5.Bits) :=
  (bs.flatMap (D10.bounce x u)).length + bs.length * (D10.bounce x u true).length

private theorem fee_append (a b : D5.Bits) :
    fee x u (a ++ b) = fee x u a + fee x u b := by
  simp only [fee,List.flatMap_append,List.length_append,Nat.add_mul]
  omega

private theorem fee_flat {α : Type} (a : List α) (f : α → D5.Bits) :
    fee x u (a.flatMap f) = (a.map fun z => fee x u (f z)).sum := by
  induction a with
  | nil => simp [fee]
  | cons z a ih => rw [List.flatMap_cons,fee_append,ih,List.map_cons,List.sum_cons]

private theorem ones (n : ℕ) :
    ((List.replicate n true).flatMap (D10.bounce x u)).length =
      n * (D10.bounce x u true).length := by
  simp only [List.length_flatMap,List.map_replicate,List.sum_replicate,smul_eq_mul]

private theorem length_contour (bs : D5.Bits) (b : Code d) :
    (D10.contour x u bs b).length =
      (D10.contour x u [] b).length + fee x u bs := by
  simp only [D10.contour,D5.tally,List.flatMap_append,List.length_append,ones,fee,
    List.length_nil,List.replicate_zero,List.flatMap_nil]
  omega

private theorem plate_fee (U M : Finset x.V) (l : D11.Names x) (v : x.V) :
    fee x u (D10.sectionBits (Contour.plate x U M l v)) =
      fee x u (D10.sectionBits (Contour.plate x U M [] v)) +
        (((l.filter fun z => z.1 == v).map Prod.snd).map fun a =>
          fee x u (D10.entryBits a)).sum := by
  let g := ((l.filter fun z => z.1 == v).map Prod.snd)
  let a := [decide (v ∈ U),decide (v ∈ M)]
  change fee x u (a ++ (g.flatMap D10.entryBits ++ [false])) =
    fee x u (a ++ [false]) + (g.map fun e => fee x u (D10.entryBits e)).sum
  rw [fee_append,fee_append,fee_append,fee_flat]
  omega

private theorem sum_names (S : Finset x.V) (l : D11.Names x)
    (h : (l.map Prod.fst).toFinset ⊆ S) :
    (∑ v ∈ S, (((l.filter fun z => z.1 == v).map Prod.snd).map fun a =>
          fee x u (D10.entryBits a)).sum) =
      (l.map fun a => fee x u (D10.entryBits a.2)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a.1 ∈ S := h (by simp)
    have hl : (l.map Prod.fst).toFinset ⊆ S := fun _ hv => h (by simp [hv])
    have he (v : x.V) :
        ((((a :: l).filter fun z => z.1 == v).map Prod.snd).map fun b =>
          fee x u (D10.entryBits b)).sum =
          (if a.1 = v then fee x u (D10.entryBits a.2) else 0) +
          (((l.filter fun z => z.1 == v).map Prod.snd).map fun b =>
            fee x u (D10.entryBits b)).sum := by
      by_cases e : a.1 = v <;> simp [e]
    simp only [he,sum_add_distrib,sum_ite_eq,if_pos ha,ih hl,List.map_cons,List.sum_cons]

private def base (U M : Finset x.V) (tail : D5.Bits) (data : x.V → D5.Bits) (b : Code d) :=
  let vs := (AH.decode x.P u b).dedup
  (D10.contour x u [] b).length +
    fee x u (vs.flatMap (D10.sectionBits ∘ Contour.plate x U M [])) +
    fee x u (tail ++ vs.flatMap data)

private theorem frame_fee {U M : Finset x.V} {l : D11.Names x}
    {tail : D5.Bits} {data : x.V → D5.Bits}
    (hc : D11.frame p x u U M l tail data = some s) :
    ∃ b, D11.planWalk p x u (U ∪ M ∪ (l.map Prod.fst).toFinset) = some b ∧
      s.length = base x u U M tail data b + (l.map fun a => fee x u (D10.entryBits a.2)).sum := by
  obtain ⟨b,hb,_,hs⟩ := Contour.frame_header p x u hc
  refine ⟨b,hb,?_⟩
  let vs := (AH.decode x.P u b).dedup
  have hn : vs.Nodup := List.nodup_dedup _
  have hl : (l.map Prod.fst).toFinset ⊆ vs.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_toFinset.mp
      (B1.walk_spec u _ b hb (mem_union_right _ hv))))
  have hs' : fee x u (vs.flatMap (D10.sectionBits ∘ Contour.plate x U M l)) =
      fee x u (vs.flatMap (D10.sectionBits ∘ Contour.plate x U M [])) +
      (l.map fun a => fee x u (D10.entryBits a.2)).sum := by
    rw [fee_flat,fee_flat,← sum_names x u _ _ hl,List.sum_toFinset _ hn,← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun v _ => plate_fee x u U M l v)
  rw [hs,length_contour,fee_append,hs']
  unfold base
  dsimp only [vs]
  omega

/-- Each descriptor bit contributes its literal, one bit to the entry tally
and two bits to the contour tally. -/
def surcharge (bs : D5.Bits) :=
  fee x u bs + 2 * (bs.length * (D10.bounce x u true).length)

private theorem entry_fee (bs : D5.Bits) :
    fee x u (D10.entryBits (.descriptor,bs)) =
      fee x u (D10.entryBits (.descriptor,[])) + surcharge x u bs := by
  change fee x u ([true,true,true] ++ (D5.tally bs.length ++ bs)) =
    fee x u ([true,true,true] ++ [false]) + surcharge x u bs
  rw [fee_append,fee_append,fee_append,D5.tally,fee_append]
  unfold surcharge
  have he : fee x u (List.replicate bs.length true) =
      2 * (bs.length * (D10.bounce x u true).length) := by
    rw [fee,ones,List.length_replicate]
    omega
  rw [he]
  omega

theorem surcharge_le (bs : D5.Bits) : surcharge x u bs ≤ 8 * bs.length := by
  have hb (b : Bool) : (D10.bounce x u b).length ≤ 2 := by
    simp only [D10.bounce]
    split <;> simp
  have ht := Nat.mul_le_mul_left bs.length (hb true)
  have hf : (bs.flatMap (D10.bounce x u)).length ≤ bs.length * 2 := by
    rw [List.length_flatMap]
    have hl := List.sum_le_card_nsmul (bs.map fun b => (D10.bounce x u b).length) 2 (by
      intro n hn
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hn
      exact hb b)
    simpa only [List.length_map,smul_eq_mul] using hl
  unfold surcharge fee
  omega

end Encoding

variable (w : Word d x.t) (r : D11.Record L p x)
def center := D6.vertex x w (D11.issuer x w (need w r))
def names (sp : D11.Probe x.V → D5.Bits) : D11.Names x :=
  (r.neg.toList.map fun a => (a.val.1,D10.Kind.correction,D10.signBits a.val.2)) ++
  (D11.baseReads L x w r.parts).map (Dictionary.readLabel x w) ++
  (D11.demands L p x w r).map fun a => (a.1.center,D10.Kind.descriptor,sp a.1)

def encode (sp : D11.Probe x.V → D5.Bits) :=
  D11.frame p x (center w r) (need w r) (D11.marks L p x w r) (names w r sp)
    (Dictionary.tailOf L p x w r) (D11.details x w r.parts)

def total (sp : D11.Probe x.V → D5.Bits) :=
  ((D11.demands L p x w r).map fun z => surcharge x (center w r) (sp z.1)).sum

theorem frozen : encode w r (D11.spelling L p x) = D11.recordCode L p x w r := rfl

private theorem locations (sp : D11.Probe x.V → D5.Bits) :
    (names w r sp).map Prod.fst = (Dictionary.namesOf L p x w r).map Prod.fst := by
  simp only [names,Dictionary.namesOf,List.map_append,List.map_map,Function.comp_def]

private theorem at_walk (sp : D11.Probe x.V → D5.Bits) {b : Code d}
    (hb : D11.planWalk p x (center w r) (route w r) = some b) :
    ∃ s, encode w r sp = some s := by
  unfold encode D11.frame
  rw [locations]
  unfold route at hb
  simp only [hb]
  exact ⟨_,rfl⟩

theorem exact_length (sp : D11.Probe x.V → D5.Bits) {e : Code d}
    (he : encode w r (fun _ => []) = some e) (hs : encode w r sp = some s) :
    s.length = e.length + total w r sp := by
  unfold encode at hs he
  obtain ⟨b,hb,hl⟩ := frame_fee x (center w r) hs
  obtain ⟨c,hc,hf⟩ := frame_fee x (center w r) he
  rw [locations] at hb hc
  have hbc := Option.some.inj (hb.symm.trans hc)
  subst c
  rw [hl,hf]
  have hx' : ((D11.demands L p x w r).map fun z =>
      fee x (center w r) (D10.entryBits (.descriptor,sp z.1))).sum =
      ((D11.demands L p x w r).map fun _ =>
      fee x (center w r) (D10.entryBits (.descriptor,[]))).sum + total w r sp := by
    unfold total
    rw [← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun z _ => entry_fee x (center w r) (sp z.1))
  simp only [names,List.map_append,List.sum_append,List.map_map,Function.comp_def]
  rw [hx']
  omega

variable {w r}

private theorem stripped_cost (w : Word d x.t) (r : D11.Record L p x) :
    ((names w r (fun _ => [])).map fun a => 2 * a.2.2.length + 4).sum =
      B1.CX.fixedNames w r := by
  simp only [names,B1.CX.fixedNames,Dictionary.readLabel,List.map_append,List.sum_append,
    List.map_map,Function.comp_def,List.length_map,List.length_nil]
  simp [Nat.mul_comm]

/-- The walk and base payload fit even before choosing any dictionary order. -/
theorem erasure (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hr : r ∈ D11.records L p x w)
    (hwalk : WalkPaid w r) (hp : price r ≤ cutL p.CQ x.n x.s) :
    ∃ e, encode w r (fun _ => []) = some e ∧ 8 * e.length ≤ price r := by
  classical
  obtain ⟨C,hcov,hpay⟩ := hwalk
  let z := center w r
  have hu : z ∈ need w r :=
    (Contour.issuer_mem x w hw _ (Contour.required_sub p x L w _ _)
      (Contour.record_nonempty p x L w (by omega) hw r hr)).2
  have hm := Dictionary.required_marks L p x w r hu
  obtain ⟨S,hsc,hs,hmark⟩ := glue (Contour.record_data p x L w r hr).2.2 hcov hm
  have hsub : route w r ⊆ S := by rw [route_eq_marks hR hg hw hr]; exact hmark
  have hle : 4 * (S.card - 1) ≤ cutL p.CQ x.n x.s := by
    have := card_le_card hsc
    dsimp only [walkCost] at hpay
    omega
  obtain ⟨b,hb,hb'⟩ := tour z _ _ hs (hmark hm) hsub hle
  obtain ⟨e,he⟩ := at_walk w r (fun _ => []) hb
  refine ⟨e,he,?_⟩
  unfold encode at he
  obtain ⟨c,hc,hl⟩ := B1.frame_length_le_linear p x z he
  rw [locations] at hc
  have hcb := Option.some.inj (hc.symm.trans hb)
  subst c
  rw [stripped_cost] at hl
  have hd := B1.CX.details_le w r (n := 4 * (S.card - 1)) (AH.decode x.P z b).dedup
    (List.nodup_dedup _) ((List.dedup_sublist _).length_le.trans
      ((AH.decode_length_le _ _ _).trans (Nat.succ_le_succ hb')))
  have := card_le_card hsc
  dsimp only [walkCost,detailCost] at hpay hd
  omega

abbrev Rule := ∀ {d : ℕ}, Plan d → Par → (x : Instc d) → D11.Probe x.V → D5.Bits

/-- A single numerical condition, using the common base code. -/
def Budget (sp : Rule) := Needed (fun {_} {L} {p} {x} w r =>
  ∀ e, encode w r (fun _ => []) = some e →
    e.length + total w r (sp L p x) ≤ cutL p.CQ x.n x.s)

def Sized (sp : Rule) := Needed (fun {_} {L} {p} {x} w r =>
  ∃ s, encode w r (sp L p x) = some s ∧ s.length ≤ cutL p.CQ x.n x.s)

theorem budget_of_sized {sp : Rule} (hs : Sized sp) : Budget sp := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn e he
  obtain ⟨s,hs,hl⟩ := hs hd Q ε h p x hx w hw ρ u r hr hk hn
  rwa [← exact_length w r _ he hs]

theorem sized_of_budget (hc : WalkBound) {sp : Rule} (hb : Budget sp) : Sized sp := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hp : price r ≤ cutL p.CQ x.n x.s :=
    (Nat.mul_le_mul_left L.charge hk).trans (fits_depth hd Q ε h p x hx)
  obtain ⟨e,he,_⟩ := erasure hx.1 hg hw hr (hc hd Q ε h p x hx w hw ρ u r hr hk hn) hp
  have hlen := hb hd Q ε h p x hx w hw ρ u r hr hk hn e he
  have hframe := he
  unfold encode at hframe
  obtain ⟨b,hb,_⟩ := Contour.frame_header p x _ hframe
  rw [locations] at hb
  obtain ⟨s,hs⟩ := at_walk w r (sp L p x) hb
  exact ⟨s,hs,(exact_length w r _ he hs).trans_le hlen⟩

theorem budget_byPrice (hc : WalkBound) : Budget B1.CX.ByPrice.spelling := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn e he
  let L := plan hd Q ε h
  let sp := B1.CX.ByPrice.spelling L p x
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hp : price r ≤ cutL p.CQ x.n x.s :=
    (Nat.mul_le_mul_left L.charge hk).trans (fits_depth hd Q ε h p x hx)
  obtain ⟨t,ht,hl⟩ := erasure hx.1 hg hw hr (hc hd Q ε h p x hx w hw ρ u r hr hk hn) hp
  have heq := Option.some.inj (ht.symm.trans he)
  subst t
  have hb : 4096 * ((D11.demands L p x w r).map fun z => (sp z.1).length).sum ≤ price r :=
    B1.CX.revised_paid hd Q ε h hx.1 ⟨w,hw,r,hr⟩
  have hf : total w r sp ≤ 8 * ((D11.demands L p x w r).map fun z => (sp z.1).length).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun z _ => surcharge_le x (center w r) (sp z.1)
  change e.length + total w r sp ≤ _
  omega

end CritFPTAS.CA1V2J.P22.K.A2.CX.Spell
end
