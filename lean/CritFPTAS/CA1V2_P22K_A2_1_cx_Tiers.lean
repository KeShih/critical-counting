import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Issuance

/-!
# The part of a dictionary index due to more expensive predecessors

The equal-or-lower price segment pays for every tie order. Split the
spelling *at the binary width of this whole segment*. Even if the
enumeration is arbitrary the initial bits fit. The only bits left
unpaid are in a suffix, whose length forces exponentially many strictly
more expensive tests earlier in the frozen enumeration.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX.Spell
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Probe)
open B1.CX (group earlier rowPrice rate extent baseBits allocation windowCost)
open B1.CX.ByPrice (testLevel exponent level_card level_row)
open private B1.CX.earlier_mem B1.CX.row_size B1.CX.active B1.CX.demand_bound B1.CX.sum_bound
  B1.CX.ByPrice.row_room from CritFPTAS.CA1V2_P22K_B1_cx
open private Spell.fee_append from CritFPTAS.CA1V2_P22K_A2_1_cx_Price
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x}

section
variable (L p x)

def tier (a : Probe x.V) :=
  (group L p x a).filter fun b => testLevel L p x b ≤ testLevel L p x a

def width (a : Probe x.V) := (Nat.digits 2 ((tier L p x a).card - 1)).length

def allowance (a : Probe x.V) := a.radius + width L p x a + 2

def inversions (a : Probe x.V) := earlier L p x a \ tier L p x a

theorem inversion_iff {a b : Probe x.V} :
    b ∈ inversions L p x a ↔ b ∈ earlier L p x a ∧ testLevel L p x a < testLevel L p x b := by
  refine mem_sdiff.trans ⟨fun h => ⟨h.1,lt_of_not_ge fun he => ?_⟩,
    fun h => ⟨h.1,fun hb => h.2.not_ge (mem_filter.mp hb).2⟩⟩
  exact h.2 (mem_filter.mpr
    ⟨B1.CX.earlier_mem L p x h.1,he⟩)

private theorem width_le (a : Probe x.V) (k : ℕ) (h : (tier L p x a).card ≤ 2^k) :
    width L p x a ≤ k := by
  apply (Nat.digits_length_le_iff (by decide : 1 < 2) _).mpr
  have : 0 < 2^k := by positivity
  omega

private theorem star_allowance (a : Probe x.V) (ha : a.radius = 2) :
    allowance L p x a ≤ baseBits d 2 := by
  have hc : (tier L p x a).card ≤ 2 ^ ((d+2)^2) := by
    refine (card_filter_le _ _).trans ((altKimi.probeGroup_card_le a).trans
      (Nat.pow_le_pow_right (by decide) ?_))
    rw [ha]
    exact x.P.gsBall_card_le _ _
  have := width_le L p x a _ hc
  unfold allowance
  change _ ≤ 2 + (d+2)^2 + 3
  omega

end

/-- This bound pays for the largest index within every tied level
simultaneously. No comparison with the tie order in ByPrice is needed. -/
theorem allowance_sum (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hδ : L.block.deltaZ1 ≤ 1)
    (s : altKimi.Source L p x) :
    ((D11.demands L p x s.v s.recd).map fun z => allowance L p x z.1).sum ≤
      windowCost s.v s.recd + allocation rate s := by
  classical
  refine le_trans (B1.CX.demand_bound s.v s.recd (allowance L p x)
    (fun I q => 3 * rowPrice rate L I q) (baseBits d 2) ?_ ?_)
      (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  · intro i
    unfold B1.CX.active
    split
    · exact star_allowance _ _ _ _ rfl
    · exact Nat.zero_le _
  intro I hi q hq
  obtain ⟨hl,_,hc⟩ := B1.CX.row_size (x := x) L s.v I.recd q
  refine (B1.CX.sum_bound _ _ _ ?_).trans
    ((Nat.mul_le_mul_right _ hl).trans (B1.CX.ByPrice.row_room L I.recd q))
  intro c hm
  unfold B1.CX.active
  split
  · have he : testLevel L p x c.test ≤ extent L I.recd q := by
      refine (level_row s.live s.mem hi hq hm).trans ?_
      rw [hc c hm]
      unfold extent
      omega
    have hb := width_le L p x c.test (exponent d (extent L I.recd q))
      ((card_le_card (monotone_filter_right _ (fun _ _ h => le_trans h he))).trans
        (level_card hR hg hδ c.test _))
    unfold allowance
    rw [hc c hm]
    omega
  · exact Nat.zero_le _

def initialBits (sp : Rule) : Rule := fun {_} L p x a =>
  (sp L p x a).take (allowance L p x a)

def suffix (sp : Rule) : Rule := fun {_} L p x a =>
  (sp L p x a).drop (allowance L p x a)

def excess (sp : Rule) (w : Word d x.t) (r : D11.Record L p x) :=
  ((D11.demands L p x w r).map fun z => (suffix sp L p x z.1).length).sum

theorem split_total (sp : Rule) (w : Word d x.t) (r : D11.Record L p x) :
    total w r (sp L p x) =
      total w r (initialBits sp L p x) + total w r (suffix sp L p x) := by
  unfold total
  rw [← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  have ha : initialBits sp L p x z.1 ++ suffix sp L p x z.1 = sp L p x z.1 :=
    List.take_append_drop _ _
  rw [← ha,surcharge,Spell.fee_append,List.length_append,Nat.add_mul]
  unfold surcharge
  omega

theorem prefix_paid (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (hR : 1 ≤ p.R) (s : altKimi.Source (plan hd Q ε h) p x) (sp : Rule) :
    512 * total s.v s.recd (initialBits sp (plan hd Q ε h) p x) ≤ price s.recd := by
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hp : 4096 * ((D11.demands L p x s.v s.recd).map fun z => allowance L p x z.1).sum ≤
      price s.recd := (Nat.mul_le_mul_left _ (allowance_sum hR hg (P7.delta_le hd Q ε h) s)).trans
        (B2.RowsCX.windows_paid hd Q ε h hR s)
  have ht : total s.v s.recd (initialBits sp L p x) ≤
      8 * ((D11.demands L p x s.v s.recd).map fun z => allowance L p x z.1).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun z _ => (surcharge_le _ _ _).trans
      (Nat.mul_le_mul_left _ (List.length_take_le _ _))
  change 512 * total s.v s.recd (initialBits sp L p x) ≤ _
  omega

def SuffixFits (sp : Rule) := Needed (fun {_} {L} {p} {x} w r =>
  ∀ e, encode w r (fun _ => []) = some e →
    total w r (suffix sp L p x) ≤
      cutL p.CQ x.n x.s - (e.length + total w r (initialBits sp L p x)))

theorem base_paid (hc : WalkBound) (sp : Rule) :
    Needed (fun {_} {L} {p} {x} w r =>
      ∀ e, encode w r (fun _ => []) = some e →
        512 * (e.length + total w r (initialBits sp L p x)) ≤ 65 * cutL p.CQ x.n x.s) := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn e he
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hp : price r ≤ cutL p.CQ x.n x.s :=
    (Nat.mul_le_mul_left L.charge hk).trans (fits_depth hd Q ε h p x hx)
  obtain ⟨t,ht,hl⟩ := erasure hx.1 hg hw hr (hc hd Q ε h p x hx w hw ρ u r hr hk hn) hp
  have hte := Option.some.inj (ht.symm.trans he)
  subst t
  have hpre : 512 * total w r (initialBits sp L p x) ≤ price r :=
    prefix_paid hd Q ε h hx.1 ⟨w,hw,r,hr⟩ sp
  change 512 * (e.length + total w r (initialBits sp L p x)) ≤ _
  omega

theorem budget_iff_suffix (hc : WalkBound) (sp : Rule) : Budget sp ↔ SuffixFits sp := by
  constructor
  · intro hB d m hd Q ε h p x hx w hw ρ u r hr hk hn e he
    have hu := hB hd Q ε h p x hx w hw ρ u r hr hk hn e he
    dsimp only at hu
    rw [split_total sp w r,← Nat.add_assoc] at hu
    exact Nat.le_sub_of_add_le' hu
  intro hs d m hd Q ε h p x hx w hw ρ u r hr hk hn e he
  have hu := hs hd Q ε h p x hx w hw ρ u r hr hk hn e he
  have hp := base_paid hc sp hd Q ε h p x hx w hw ρ u r hr hk hn e he
  dsimp only at hp hu
  rw [split_total sp w r]
  omega

theorem budget_of_excess (hc : WalkBound) {sp : Rule}
    (hE : Needed (fun {_} {_} {p} {x} w r =>
      4096 * excess sp w r ≤ 447 * cutL p.CQ x.n x.s)) : Budget sp := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn e he
  have hu := hE hd Q ε h p x hx w hw ρ u r hr hk hn
  have hp := base_paid hc sp hd Q ε h p x hx w hw ρ u r hr hk hn e he
  dsimp only at hp hu
  have hs : total w r (suffix sp (plan hd Q ε h) p x) ≤ 8 * excess sp w r := by
    unfold excess
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun _ _ => surcharge_le _ _ _
  rw [split_total sp w r]
  omega

section Inversions
variable {a : Probe x.V}

theorem tier_card (L : Plan d) (p : Par) (x : Instc d) (a : Probe x.V) :
    (tier L p x a).card ≤ 2 ^ width L p x a := by
  have : (tier L p x a).card - 1 < 2 ^ width L p x a :=
    Nat.lt_base_pow_length_digits (by decide)
  omega

private theorem count_before (ha : a ∈ D11.probes L p x) :
    D11.testRank L p x (D11.testGroup L p x a) a + 1 ≤
      (inversions L p x a).card + (tier L p x a).card := by
  have hm : a ∈ group L p x a := mem_filter.mpr ⟨ha,rfl,rfl,rfl⟩
  exact le_trans (B1.CX.ByPrice.rank_lt hm (le_refl (testLevel L p x a)))
    (Nat.le_add_left _ _)

/-- The k-th excess bit (numbered from zero) forces predecessors whose
least realizing prices are all strictly greater than the demand's. -/
theorem excess_forces_inversions (ha : a ∈ D11.probes L p x) {k : ℕ}
    (hk : k < (suffix D11.spelling L p x a).length) :
    2 ^ (width L p x a + k) + 1 ≤ (inversions L p x a).card + (tier L p x a).card := by
  rw [suffix,List.length_drop,allowance,altKimi.spelling_length] at hk
  apply le_trans _ (count_before ha)
  refine Nat.succ_le_succ ((Nat.lt_digits_length_iff (by decide) _).mp ?_)
  omega

theorem excess_le_inversions (ha : a ∈ D11.probes L p x) :
    (suffix D11.spelling L p x a).length ≤
      (Nat.digits 2 (inversions L p x a).card).length := by
  apply le_of_not_gt
  intro h
  have hc := excess_forces_inversions ha h
  rw [pow_add] at hc
  have hb := tier_card L p x a
  have hi : (inversions L p x a).card <
      2 ^ (Nat.digits 2 (inversions L p x a).card).length :=
    Nat.lt_base_pow_length_digits (by decide)
  have hu := Nat.mul_le_mul_left (2 ^ width L p x a) hi
  rw [Nat.mul_succ] at hu
  have hh := Nat.le_mul_of_pos_left (inversions L p x a).card
    (show 0 < 2 ^ width L p x a by positivity)
  omega

def inversionBits (w : Word d x.t) (r : D11.Record L p x) :=
  ((D11.demands L p x w r).map fun z =>
    (Nat.digits 2 (inversions L p x z.1).card).length).sum

theorem inversion_bound (hw : x.P.live w) (hr : r ∈ D11.records L p x w) :
    excess D11.spelling w r ≤ inversionBits w r := by
  apply List.sum_le_sum
  rintro ⟨a,b⟩ h
  exact excess_le_inversions (P22.demand_probe L p x w hw r hr h).1

theorem budget_of_inversions (hc : WalkBound)
    (hi : Needed (fun {_} {_} {p} {x} w r =>
      4096 * inversionBits w r ≤ 447 * cutL p.CQ x.n x.s)) : Budget D11.spelling := by
  apply budget_of_excess hc
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
  exact (Nat.mul_le_mul_left _ (inversion_bound hw hr)).trans
    (hi hd Q ε h p x hx w hw ρ u r hr hk hn)

end Inversions

end CritFPTAS.CA1V2J.P22.K.A2.CX.Spell
end
