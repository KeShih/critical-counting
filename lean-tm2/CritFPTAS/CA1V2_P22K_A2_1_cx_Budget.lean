import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Rows
import CritFPTAS.CA1V2_P22K_B1_cx

/-!
# The standalone code budget

The B1 estimates on descriptor lengths and header multiplicity apply
before the code is known to exist. Use them here on just the retained
records with nonzero value. Unlike a schedule estimate, this calculation
only has to pay the one record, including eight symbols per descriptor
bit in the upper bound.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open B1.CX (rowSum windowCost walkCost detailCost PrefixCount)
open private B1.CX.name_cost from CritFPTAS.CA1V2_P22K_B1_cx

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x}

/-- A row can be charged according to the entire record. -/
abbrev RankAllowance := ∀ {d : ℕ} {L : Plan d} {p : Par} {x : Instc d},
  Word d x.t → D11.Record L p x → IRec2 d → D4.Inc d → ℕ

def CoverCost (w : Word d x.t) (r : D11.Record L p x) (f : IRec2 d → D4.Inc d → ℕ) :=
  ∃ C : Finset x.V, SCLevelsN1518.isConn x.P.GS C ∧ route w r ⊆ C ∧
    let n := 4 * (C.card - 1)
    walkCost w r n (detailCost r n) +
      8 * (windowCost w r + rowSum r (fun I q => 3 * f I q)) ≤ price r

theorem volume_of_cover {f : IRec2 d → D4.Inc d → ℕ} (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hcov : CoverCost w r f) (hrank : PrefixCount w r f) : Volume w r := by
  obtain ⟨C,hc,hsub,hpay⟩ := hcov
  let n := 4 * (C.card-1)
  refine ⟨C,detailCost r n,hc,hsub,B1.CX.details_le w r,?_⟩
  have hb : B1.CX.bits w r ≤ windowCost w r + rowSum r (fun I q => 3 * f I q) :=
    (B1.CX.bits_bound w r).trans (Nat.add_le_add (B1.CX.windows_le w r)
      (B1.CX.rank_le_rows hR hg hrank))
  rw [B1.CX.name_cost]
  dsimp only [walkCost,n] at hpay ⊢
  omega

def Needed (P : ∀ {d : ℕ} {L : Plan d} {p : Par} {x : Instc d},
    Word d x.t → D11.Record L p x → Prop) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (r : D11.Record (plan hd Q ε h) p x),
      r ∈ D11.records (plan hd Q ε h) p x w → Retained (plan hd Q ε h) p x r →
      AH.setE1 (piece Q (plan hd Q ε h) p x w ρ r.parts u.fixed) ≠ 0 → P w r

/-- Sufficient geometric estimate, independent of descriptor enumeration. -/
def CoverBound (A : RankAllowance) := Needed (fun w r => CoverCost w r (A w r))

/-- Sufficient enumeration estimate. Only full claims with nonempty
bad set and radius different from two appear in the count. -/
def RankBound (A : RankAllowance) := Needed (fun w r => PrefixCount w r (A w r))

theorem fits_of_bounds {A : RankAllowance} (hc : CoverBound A) (hr : RankBound A) :
    S1.CodeFits := by
  apply codeFits_of_volume
  intro d m hd Q ε h p x hx w hw ρ u r hm hk hn
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact volume_of_cover hx.1 hg (hc hd Q ε h p x hx w hw ρ u r hm hk hn)
    (hr hd Q ε h p x hx w hw ρ u r hm hk hn)

/-- Necessary cost at the actual enumeration order. No worst-case
bound on the cardinality of a dictionary group enters this estimate. -/
def probeFloor (w : Word d x.t) (r : D11.Record L p x) :=
  ((D11.demands L p x w r).map fun z =>
    4 * (z.1.radius + (Nat.digits 2 (D11.testRank L p x (D11.testGroup L p x z.1) z.1)).length +
      4)).sum

theorem floor_le {s : D10.Code d} (hc : D11.recordCode L p x w r = some s) :
    probeFloor w r ≤ s.length := by
  refine le_trans ?_ (B1.CX.bits_le_code w r hc)
  unfold probeFloor B1.CX.bits
  generalize D11.demands L p x w r = ds
  induction ds with
  | nil => simp
  | cons z ds ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,altKimi.spelling_length] at ih ⊢
    omega

theorem floor_required (hA : A2_1) :
    Needed (fun {_} {_} {p} {x} w r => probeFloor w r ≤ cutL p.CQ x.n x.s) := by
  intro d m hd Q ε h p x hx w hw ρ u r hm hk hn
  obtain ⟨s,hs,hl⟩ := (S1.pieces_of_a2_1 hA).1 hd Q ε h p x hx w hw ρ u r hm hk hn
  exact (floor_le hs).trans hl

end CritFPTAS.CA1V2J.P22.K.A2.CX
end
