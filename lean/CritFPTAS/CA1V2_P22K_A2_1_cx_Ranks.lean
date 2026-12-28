import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Cover
import CritFPTAS.CA1V2_P22K_B1_cx_Levels

/-!
# The cost of earlier change tests in one record

The proof of packets.md:51 needs a bound on the sum of the descriptor
lengths. Separate the tests with short realizations in any word.
For the rest the relevant quantity is the sum of the bit lengths of the
counts of distinct earlier bad sets. These counts refer to the actual
order in D11.spelling. Both upper and lower estimates use that same order.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX

open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Probe)
open B1.CX (group earlier extra baseBits capExponent bits windowBits windowCost
  walkCost detailCost)
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x}

section Foreign
variable (L p x)

/-- A test of radius two is paid for by the ball. At any other radius,
remove all change tests admitting a realization at that radius. -/
def longSets (a : Probe x.V) : Finset (Finset x.V) :=
  if a.radius = 2 then ∅ else
    B1.CX.outliers L p x a a.radius

theorem long_le_rank (a : Probe x.V) :
    (longSets L p x a).card ≤ D11.testRank L p x (group L p x a) a := by
  unfold longSets
  split
  · simp
  unfold B1.CX.outliers
  refine (card_filter_le _ _).trans ((card_le_card sdiff_subset).trans
    (card_image_le.trans ?_))
  exact (B1.CX.earlier_card L p x a).le

/-- Every set charged here comes from a *named* Z4 row of a larger
terminal window. No assumption on that row's numerical value is needed. -/
theorem long_origin (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (a : Probe x.V) (S : Finset x.V) (hs : S ∈ longSets L p x a) :
    a.full = true ∧ a.radius ≠ 2 ∧
    ∃ (v : Word d x.t) (R : D11.Record L p x) (I : Part d x.t)
        (q : D4.Inc d) (c : D11.Claim x.V),
      x.P.live v ∧ R ∈ D11.records L p x v ∧ I ∈ R.parts ∧ q ∈ D4.rows I.recd ∧
      q.1.term = .z4 ∧ q.2.nm.isSome ∧ a.radius < I.recd.base.term.span ∧
      c ∈ D11.changeClaims L x v I.recd q ∧ c.test ∈ earlier L p x a ∧ c.test.bad = S := by
  unfold longSets at hs
  split at hs
  · simp at hs
  rename_i hne
  obtain ⟨hf,ho⟩ := B1.CX.outliers_origin L p x hR hg a hne a.radius S hs
  exact ⟨hf,hne,ho⟩

def longBits (a : Probe x.V) := (Nat.digits 2 (longSets L p x a).card).length

theorem longBits_le (a : Probe x.V) :
    longBits L p x a + a.radius + 2 ≤ (D11.spelling L p x a).length := by
  have h := Nat.le_length_digits_le 2 _ _ (long_le_rank L p x a)
  rw [altKimi.spelling_length]
  unfold longBits
  change (Nat.digits 2 (longSets L p x a).card).length ≤
    (Nat.digits 2 (D11.testRank L p x (D11.testGroup L p x a) a)).length at h
  omega

theorem spelling_le (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hδ : L.block.deltaZ1 ≤ 1)
    (a : Probe x.V) : (D11.spelling L p x a).length ≤
      6 * baseBits d a.radius + longBits L p x a := by
  by_cases h₀ : a.radius = 0
  · have hb := altKimi.spelling_length_le_ball (L := L) (p := p) (x := x) a
    simp [h₀,baseBits,capExponent] at hb ⊢
    omega
  refine (B1.CX.spelling_bound L p x a).trans ?_
  unfold B1.CX.changeBits
  split
  · omega
  rename_i hne
  let k := (3*d+11)*a.radius+d+2
  have hk : k+1 ≤ 5 * baseBits d a.radius := by
    have := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero h₀)
    simp only [k,baseBits,if_neg hne,capExponent,Nat.add_mul,Nat.mul_assoc]
    omega
  have hu : (extra L p x a).card ≤ 2^k + (longSets L p x a).card := by
    rw [longSets,if_neg hne]
    exact B1.CX.extra_card L p x hR hg hδ a a.radius le_rfl
  have hl : (longSets L p x a).card < 2 ^ longBits L p x a :=
    Nat.lt_base_pow_length_digits (by decide)
  have hv : (extra L p x a).card < 2 ^ (k + longBits L p x a + 1) := by
    have h₁ : 2^k ≤ 2^(k+longBits L p x a) := Nat.pow_le_pow_right (by decide) (by omega)
    have h₂ : 2^longBits L p x a ≤ 2^(k+longBits L p x a) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ]
    omega
  have := (Nat.digits_length_le_iff (by decide) _).mpr hv
  omega

end Foreign

def longCost (w : Word d x.t) (r : D11.Record L p x) :=
  ((D11.demands L p x w r).map fun z => longBits L p x z.1).sum

theorem longCost_le (w : Word d x.t) (r : D11.Record L p x) :
    longCost w r ≤ bits w r := by
  exact List.sum_le_sum fun z _ => le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) (longBits_le L p x z.1))

theorem bits_le (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hδ : L.block.deltaZ1 ≤ 1)
    (w : Word d x.t) (r : D11.Record L p x) :
    bits w r ≤ 6 * windowCost w r + longCost w r := by
  refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (B1.CX.windows_le w r)) _)
  unfold windowBits longCost
  rw [← List.sum_map_mul_left,← List.sum_map_add]
  exact List.sum_le_sum fun z _ => spelling_le L p x hR hg hδ z.1

theorem longCost_required (hA : A2_1) :
    Needed (fun {_} {_} {p} {x} w r => 4 * longCost w r ≤ cutL p.CQ x.n x.s) := by
  intro d m hd Q ε h p x hx w hw ρ u r hm hk hn
  obtain ⟨s,hs,hl⟩ := (S1.pieces_of_a2_1 hA).1 hd Q ε h p x hx w hw ρ u r hm hk hn
  exact (Nat.mul_le_mul_left 4 (longCost_le w r)).trans
    ((Nat.le_add_right _ _).trans ((B1.CX.bits_le_code w r hs).trans hl))

end CritFPTAS.CA1V2J.P22.K.A2.CX
end
