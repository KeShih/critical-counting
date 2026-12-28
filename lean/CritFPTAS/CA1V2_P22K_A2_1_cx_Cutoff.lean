import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Ranks
import CritFPTAS.CA1V2_P22K_Rows_cx_Windows
import CritFPTAS.CA1V2_P22K_A2_1_cx_Signs
import CritFPTAS.CA1V2_P22K_A2_1_cx_Tape
import CritFPTAS.CA1V2_P22K_B1_cx_Tour

/-!
# The public cutoff for a single record

Pay for the header, walk and remaining payload separately from the descriptor
spellings. At the public cutoff, exceptionally expensive spellings in an
otherwise small record can use the unused part of the grade budget.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX

open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open B1.CX (bits walkCost detailCost windowCost)
open private B1.CX.name_cost from CritFPTAS.CA1V2_P22K_B1_cx
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x}

def Fits (w : Word d x.t) (r : D11.Record L p x) :=
  ∃ s, D11.recordCode L p x w r = some s ∧ s.length ≤ cutL p.CQ x.n x.s

/-- The geometric and fixed data bound. All stars, signs and participating
parts can share the same connecting vertices. -/
def WalkPaid (w : Word d x.t) (r : D11.Record L p x) :=
  ∃ C : Finset x.V, LocalCovers x.P.GS (D11.footprints L p x w r.parts r.neg) C ∧
    let n := 4 * (C.card - 1)
    8 * walkCost w r n (detailCost r n) ≤ price r

def WalkBound := Needed WalkPaid

/-- This is an aggregate allowance, at the actual public cutoff. -/
def LongBound := Needed (fun {_} {_} {p} {x} w r => 10 * longCost w r ≤ cutL p.CQ x.n x.s)

theorem fits_of_public (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hr : r ∈ D11.records L p x w)
    (hwalk : WalkPaid w r) (hprice : price r ≤ cutL p.CQ x.n x.s)
    (hbits : 64 * bits w r ≤ 7 * cutL p.CQ x.n x.s) : Fits w r := by
  classical
  obtain ⟨C,hcov,hpay⟩ := hwalk
  let z := D6.vertex x w (D11.issuer x w (need w r))
  have hu : z ∈ need w r :=
    (Contour.issuer_mem x w hw _ (Contour.required_sub p x L w _ _)
      (Contour.record_nonempty p x L w (by omega) hw r hr)).2
  have hm := Dictionary.required_marks L p x w r hu
  obtain ⟨S,hsc,hs,hmark⟩ := glue (Contour.record_data p x L w r hr).2.2 hcov hm
  have hsub : route w r ⊆ S := by rw [route_eq_marks hR hg hw hr]; exact hmark
  let n := 4 * (S.card - 1)
  have h : walkCost w r n (detailCost r n) + 8 * bits w r ≤ cutL p.CQ x.n x.s := by
    have := card_le_card hsc
    dsimp only [walkCost,detailCost,n] at hpay ⊢
    omega
  have hle : 4 * (S.card - 1) ≤ cutL p.CQ x.n x.s := by
    unfold walkCost at h
    dsimp only [n] at h
    omega
  obtain ⟨b,hwalk,hl⟩ := tour z _ _ hs (hmark hm) hsub hle
  have he : ∃ s, D11.recordCode L p x w r = some s := by
    change ∃ s, D11.frame p x z (need w r) (D11.marks L p x w r)
      (Dictionary.namesOf L p x w r) (Dictionary.tailOf L p x w r)
      (D11.details x w r.parts) = some s
    unfold D11.frame
    unfold route at hwalk
    simp only [hwalk]
    exact ⟨_,rfl⟩
  obtain ⟨s,hs'⟩ := he
  obtain ⟨b',hw',hlen⟩ := B1.recordCode_length_le_linear w r hs'
  have eq : b = b' := Option.some.inj (hwalk.symm.trans hw')
  subst b'
  refine ⟨s,hs',hlen.trans ?_⟩
  have hsum := B1.CX.details_le w r (n := n) (AH.decode x.P z b).dedup
    (List.nodup_dedup _) ((List.dedup_sublist _).length_le.trans
      ((AH.decode_length_le _ _ _).trans (Nat.succ_le_succ hl)))
  rw [B1.CX.name_cost]
  have hm' : n + 4 * (3 * (n+1) + (B1.CX.fixedNames w r + 2 * bits w r) +
        (Dictionary.tailOf L p x w r).length + detailCost r n) + 8 ≤ cutL p.CQ x.n x.s := by
    unfold walkCost at h
    omega
  apply le_trans _ hm'
  exact Nat.add_le_add_right (Nat.add_le_add hl (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl))
      _) _) hsum))) _

/-- A record can contain arbitrarily many ordinary claims. Count only
exceptional demands whose earlier named sets cost more than the indicated
multiple of the elementary window estimate. -/
def exceptions (w : Word d x.t) (r : D11.Record L p x) :=
  (D11.demands L p x w r).filter fun z =>
    decide (26 * B1.CX.baseBits d z.1.radius < longBits L p x z.1)

def SparseBound := Needed (fun w r => (exceptions w r).length ≤ 5120)

section AtPlan
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

theorem exceptions_le {r : D11.Record L₀ p x} (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hr : r ∈ D11.records L₀ p x w) :
    57344 * longCost w r ≤ 57344 * (26 * windowCost w r) +
      (exceptions w r).length * cutL p.CQ x.n x.s := by
  have ha (z : D11.Probe x.V × Bool) (hz : z ∈ D11.demands L₀ p x w r) :
      57344 * longBits L₀ p x z.1 ≤ cutL p.CQ x.n x.s := by
    obtain ⟨a,b⟩ := z
    have hp := (P22.demand_probe L₀ p x w hw r hr hz).1
    have hu := B2.RowsCX.global_width hd Q ε h hx a hp
    have hm := longBits_le L₀ p x a
    change 57344 * longBits L₀ p x a ≤ _
    omega
  refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left 57344
    (Nat.mul_le_mul_left 26 (B1.CX.windows_le w r))) _)
  unfold longCost B1.CX.windowBits exceptions
  generalize D11.demands L₀ p x w r = zs at ha ⊢
  induction zs with
  | nil => simp
  | cons z zs ih =>
    specialize ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    specialize ha z List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.filter_cons]
    split
    · rw [List.length_cons,Nat.succ_mul _ (cutL p.CQ x.n x.s)]
      omega
    · rename_i hno
      have := le_of_not_gt (mt decide_eq_true hno)
      omega

theorem long_of_sparse {r : D11.Record L₀ p x} (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hr : r ∈ D11.records L₀ p x w) (hk : Retained L₀ p x r)
    (hs : (exceptions w r).length ≤ 5120) : 10 * longCost w r ≤ cutL p.CQ x.n x.s := by
  have hp : price r ≤ cutL p.CQ x.n x.s :=
    (Nat.mul_le_mul_left (L₀).charge hk).trans (fits_depth hd Q ε h p x hx)
  let s : altKimi.Source L₀ p x := ⟨w,hw,r,hr⟩
  have hwin : 4096 * windowCost w r ≤ price r :=
    le_trans (Nat.mul_le_mul_left 4096 (Nat.le_add_right (windowCost w r)
      (B1.CX.allocation B2.RowsCX.rankRate s)))
      (B2.RowsCX.windows_paid hd Q ε h hx.1 s)
  have hu := exceptions_le hd Q ε h hx hw hr
  have hh := Nat.mul_le_mul_right (cutL p.CQ x.n x.s) hs
  omega

theorem fits_of_long {r : D11.Record L₀ p x} (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hr : r ∈ D11.records L₀ p x w) (hk : Retained L₀ p x r)
    (hwalk : WalkPaid w r) (hlong : 10 * longCost w r ≤ cutL p.CQ x.n x.s) : Fits w r := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hp : price r ≤ cutL p.CQ x.n x.s :=
    (Nat.mul_le_mul_left (L₀).charge hk).trans (fits_depth hd Q ε h p x hx)
  let s : altKimi.Source L₀ p x := ⟨w,hw,r,hr⟩
  have hwin : 4096 * windowCost w r ≤ price r :=
    le_trans (Nat.mul_le_mul_left 4096 (Nat.le_add_right (windowCost w r)
      (B1.CX.allocation B2.RowsCX.rankRate s)))
      (B2.RowsCX.windows_paid hd Q ε h hx.1 s)
  have hb := bits_le hx.1 hg (P7.delta_le hd Q ε h) w r
  exact fits_of_public hx.1 hg hw hr hwalk hp (by omega)

/-- The full allowance of the proposed price order, applied to the same
record, suffices for issuance. A comparison of totals suffices. -/
theorem fits_of_price_comparison {r : D11.Record L₀ p x} (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hr : r ∈ D11.records L₀ p x w) (hk : Retained L₀ p x r)
    (hwalk : WalkPaid w r) (hcmp : bits w r ≤
      ((D11.demands L₀ p x w r).map fun z =>
        (B1.CX.ByPrice.spelling L₀ p x z.1).length).sum + cutL p.CQ x.n x.s / 10) :
    Fits w r := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hp : price r ≤ cutL p.CQ x.n x.s :=
    (Nat.mul_le_mul_left (L₀).charge hk).trans (fits_depth hd Q ε h p x hx)
  have hb' : 4096 * ((D11.demands L₀ p x w r).map fun z =>
      (B1.CX.ByPrice.spelling L₀ p x z.1).length).sum ≤ price r :=
    B1.CX.revised_paid hd Q ε h hx.1 ⟨w,hw,r,hr⟩
  exact fits_of_public hx.1 hg hw hr hwalk hp (by omega)

end AtPlan

theorem longBound_of_sparse (hs : SparseBound) : LongBound := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
  exact long_of_sparse hd Q ε h hx hw hr hk (hs hd Q ε h p x hx w hw ρ u r hr hk hn)

theorem fits_of_walk_long (hwk : WalkBound) (hlg : LongBound) : S1.CodeFits := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
  exact fits_of_long hd Q ε h hx hw hr hk (hwk hd Q ε h p x hx w hw ρ u r hr hk hn)
    (hlg hd Q ε h p x hx w hw ρ u r hr hk hn)

end CritFPTAS.CA1V2J.P22.K.A2.CX
end

/-!
# Issuance after removing all correction costs

The connected cover of the whole record can use one paid patch per sign.
The remaining local covering question involves only the participating
parts. The argument uses the B1 estimate for the same fixed payload.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open B1.CX (bits walkCost detailCost windowCost fieldsCost)
open private B1.CX.walk_le from CritFPTAS.CA1V2_P22K_B1_cx_Tour
open private B1.CX.cost from CritFPTAS.CA1V2_P22K_B1_cx
set_option maxHeartbeats 370000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x}

open private B1.CX.active B1.CX.demand_bound B1.CX.row_size B1.CX.sum_bound
  from CritFPTAS.CA1V2_P22K_B1_cx

/-- Only the full tests of the issuing rows can have expensive ranks.
Stars and one-sided tests contribute nothing, even for unboundedly
many correction signs. -/
theorem exceptions_rows (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    (r : D11.Record L p x) :
    (exceptions w r).length ≤ 3 * (r.parts.flatMap fun I => D4.rows I.recd).length := by
  classical
  let f (a : D11.Probe x.V) := if 26 * B1.CX.baseBits d a.radius < longBits L p x a then 1 else 0
  have he : (exceptions w r).length = ((D11.demands L p x w r).map fun z => f z.1).sum := by
    unfold exceptions
    generalize D11.demands L p x w r = zs
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.filter_cons,List.map_cons,List.sum_cons]
      split
      · rename_i hh
        rw [List.length_cons,ih,show f z.1 = 1 from if_pos (of_decide_eq_true hh),Nat.add_comm]
      · rename_i hh
        rw [ih,show f z.1 = 0 from if_neg (mt decide_eq_true hh),zero_add]
  have ho (a : D11.Probe x.V) (ha : a.full ≠ true) : f a = 0 := by
    have hz : longSets L p x a = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun S hs => ha (long_origin L p x hR hg a S hs).1
    simp [f,longBits,hz]
  have hh (cs : List (D11.Claim x.V)) : (cs.map (B1.CX.active f)).sum =
      ((cs.filter fun c => c.test.full).map (B1.CX.active f)).sum := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.filter_cons,List.map_cons,List.sum_cons,ih]
      split
      · rfl
      · rename_i hn
        simp [B1.CX.active,ho _ hn]
  rw [he]
  refine le_trans (B1.CX.demand_bound w r f (fun _ _ => 3) 0 ?_ ?_) ?_
  · intro i
    simp [B1.CX.active,f,longBits,longSets,D11.starClaim]
  · intro I _ q _
    rw [hh]
    have hsize := (B1.CX.row_size (x := x) L w I.recd q).2.1
    refine le_trans ?_ (Nat.mul_le_mul_right 1 hsize)
    apply B1.CX.sum_bound
    intro c _
    unfold B1.CX.active f
    split_ifs <;> omega
  · rw [Nat.mul_zero,zero_add,B1.CX.rowSum,List.length_flatMap,← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro I _
    change ((D4.rows I.recd).map fun _ => 3).sum ≤ 3 * (D4.rows I.recd).length
    generalize D4.rows I.recd = qs
    induction qs with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; omega

section AtGrade
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

theorem exceptions_grade {r : D11.Record L₀ p x} (hR : 1 ≤ p.R) (hr : r ∈ D11.records L₀ p x w) :
    (exceptions w r).length ≤ 3 * D8.zGrade r.parts := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  apply (exceptions_rows hR hg w r).trans
  rw [List.length_flatMap,D8.zGrade]
  apply Nat.mul_le_mul_left
  apply List.sum_le_sum
  intro I hI
  have he := (B2.RowsCX.part_bounds hd Q ε h hR hr hI).1
  change (D4.rows I.recd).length ≤ I.cost
  rw [D4.rows,List.length_zip,he,IRec.cost]
  omega

theorem fits_low_grade {r : D11.Record L₀ p x} (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hr : r ∈ D11.records L₀ p x w) (hk : Retained L₀ p x r)
    (hwalk : WalkPaid w r) (hs : D8.zGrade r.parts ≤ 1706) : Fits w r := by
  have he := exceptions_grade hd Q ε h hx.1 hr
  exact fits_of_long hd Q ε h hx hw hr hk hwalk (long_of_sparse hd Q ε h hx hw hr hk (by omega))

end AtGrade

def signData (r : D11.Record L p x) :=
  (r.neg.toList.map fun a => 2 * (D10.signBits a.val.2).length + 4).sum

def partData (w : Word d x.t) (r : D11.Record L p x) :=
  ((D11.baseReads L x w r.parts).map fun a => 2 * a.2.length + 4).sum +
    (detailCost r 0 - 3)

def PartCover (w : Word d x.t) (r : D11.Record L p x) :=
  ∃ C : Finset x.V, LocalCovers x.P.GS (D11.footprints L p x w r.parts ∅) C ∧
    2048 * C.card ≤ L.charge * D8.zGrade r.parts

def PartFields (w : Word d x.t) (r : D11.Record L p x) :=
  128 * partData w r ≤ L.charge * D8.zGrade r.parts

theorem empty_parts (h : r.parts = []) : PartCover w r ∧ PartFields w r := by
  constructor
  · refine ⟨∅,?_,by simp⟩
    intro F hf
    simp [D11.footprints,h] at hf
  · simp [PartFields,partData,detailCost,B1.CX.cost,B1.CX.rowSum,D11.baseReads,h]

section Selected
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "A" => (D0.margin hd ε + 1)
local notation "P" => (D0.lengthPrice hd ε + 1)
local notation "D" => ((d+2)^2)

private theorem rearrange_price (a p n b : ℕ) :
    4096 * (8192 * b * a * p) * n = 2097152 * (16 * p * n * b * a) := by ring

theorem signs_paid {r : D11.Record L₀ p x} (hR : 1 ≤ p.R) (hw : x.P.live w)
    (hr : r ∈ D11.records L₀ p x w) :
    1024 * (patches w r).card + 64 * signData r ≤
      (L₀).charge * D11.signCost L₀ p x r.neg := by
  let N := D11.signCost L₀ p x r.neg
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hparam := (B2.RowsCX.small_parameters hd Q ε h).2.2.2.2.2.1
  have hu : 2 * (L₀).block.g + 68 ≤ 16 * P := by omega
  have hs : signData r ≤ 16 * P * N :=
    (SignTape.sum_le hR hg r).trans (Nat.mul_le_mul_right _ hu)
  have hc : (patches w r).card ≤ 16 * P * N * D := (patches_card hw hr).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  have hh : 16 * P * N ≤ 16 * P * N * D :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hi : 16 * P * N * D ≤ 16 * P * N * D * A :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos (D0.margin hd ε))
  refine le_trans ?_ (Nat.mul_le_mul_right N (B2.RowsCX.contour_price hd Q ε h))
  rw [rearrange_price]
  omega

theorem walk_of_parts {r : D11.Record L₀ p x} (hR : 1 ≤ p.R) (hw : x.P.live w)
    (hr : r ∈ D11.records L₀ p x w) (hc : PartCover w r) (hf : PartFields w r) :
    WalkPaid w r := by
  let s : altKimi.Source L₀ p x := ⟨w,hw,r,hr⟩
  obtain ⟨C,hcov,hc⟩ := hc
  let U := C ∪ patches w r
  have hcov' : LocalCovers x.P.GS (D11.footprints L₀ p x w r.parts r.neg) U :=
    B1.CX.merged s hcov
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨z,hz⟩ := Contour.record_nonempty p x L₀ w (by omega) hw r hr
  have hm := Dictionary.required_marks L₀ p x w r hz
  obtain ⟨S,hs,_,hsub⟩ := glue (Contour.record_data p x L₀ w r hr).2.2 hcov' hm
  have hpos : 1 ≤ U.card := card_pos.mpr ⟨z,hs (hsub hm)⟩
  have hpay : 1024 * U.card + 64 * (partData w r + signData r) ≤ price r := by
    have hs := signs_paid hd Q ε h hR hw hr
    have hu : U.card ≤ C.card + (patches w r).card := card_union_le _ _
    unfold PartFields at hf
    rw [price,Nat.mul_add (L₀).charge]
    omega
  have ha : 4096 * windowCost w r ≤ price r :=
    le_trans (Nat.mul_le_mul_left 4096 (Nat.le_add_right (windowCost w r)
      (B1.CX.allocation B2.RowsCX.rankRate s))) (B2.RowsCX.windows_paid hd Q ε h hR s)
  have hb : 4096 * s.charge ≤ price r :=
    Nat.mul_le_mul_right _ (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (B2.RowsCX.contour_price hd Q ε h))
  have he : fieldsCost s ≤ partData w r + signData r + 3 := by
    dsimp only [fieldsCost,partData,signData,s]
    omega
  refine ⟨U,hcov',?_⟩
  have hu : walkCost w r (4 * (U.card-1)) (detailCost r (4 * (U.card-1))) ≤
      100 * U.card + 4 * fieldsCost s + 4 * s.charge + 20 * windowCost w r :=
    B1.CX.walk_le s U.card hpos
  change 8 * walkCost w r (4 * (U.card - 1)) (detailCost r (4 * (U.card - 1))) ≤ price r
  omega

theorem fits_correction {r : D11.Record L₀ p x} (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hr : r ∈ D11.records L₀ p x w) (hk : Retained L₀ p x r)
    (he : r.parts = []) : Fits w r := by
  obtain ⟨hc,hf⟩ := empty_parts (w := w) he
  exact fits_low_grade hd Q ε h hx hw hr hk (walk_of_parts hd Q ε h hx.1 hw hr hc hf)
    (by simp [D8.zGrade,he])

end Selected

/-- Quantitative obligations only on nonempty lists of participating parts. -/
def CoverParts := Needed (fun w r => r.parts ≠ [] → PartCover w r)
def FieldsParts := Needed (fun w r => r.parts ≠ [] → PartFields w r)
def DenseRanks := Needed (fun {_} {_} {p} {x} w r => 1706 < D8.zGrade r.parts →
  5120 < (exceptions w r).length →
  10 * longCost w r ≤ cutL p.CQ x.n x.s)

theorem walkBound_of_parts (hc : CoverParts) (hf : FieldsParts) : WalkBound := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
  apply walk_of_parts hd Q ε h hx.1 hw hr
  · by_cases he : r.parts = []
    · exact (empty_parts he).1
    exact hc hd Q ε h p x hx w hw ρ u r hr hk hn he
  · by_cases he : r.parts = []
    · exact (empty_parts he).2
    exact hf hd Q ε h p x hx w hw ρ u r hr hk hn he

theorem longBound_of_dense (hl : DenseRanks) : LongBound := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
  rcases le_or_gt (exceptions w r).length 5120 with hs|hs
  · exact long_of_sparse hd Q ε h hx hw hr hk hs
  have he := exceptions_grade hd Q ε h hx.1 hr
  exact hl hd Q ε h p x hx w hw ρ u r hr hk hn (by omega) hs

theorem fits_of_parts (hc : CoverParts) (hf : FieldsParts) (hl : DenseRanks) : S1.CodeFits :=
  fits_of_walk_long (walkBound_of_parts hc hf) (longBound_of_dense hl)

end CritFPTAS.CA1V2J.P22.K.A2.CX
end
