import CritFPTAS.CA1V2_P16K3_ArrowWire
import CritFPTAS.CA1V2_P16K3_G4

/-!
# Scalar inputs to a fixed receiver

Count possible connections by the declarations accepting each demand.
For each physical or phase key the column estimate is applied once per
slot, across all issuing pivots.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P7K P7K.S2w ReqScalar
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d : ℕ} (L : Plan d) (x : Instc d) (w : Word d x.t)

def demandMenu : Finset (D4.Inc d) :=
  ((univ : Finset (Fin x.t)).biUnion fun j =>
    (univ : Finset (Fin d)).biUnion fun s =>
      (D4.atSlot L x w j.val j.val none s).toFinset).filter (fun q => D4.demand q.1)

theorem mem_demandMenu {r : D4.Inc d} :
    r ∈ demandMenu L x w ↔ (∃ j : Fin x.t, ∃ s,
      r ∈ D4.atSlot L x w j.val j.val none s) ∧ D4.demand r.1 = true := by
  simp [demandMenu]

theorem demand_column_bare (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (F : D4.Inc d → ℝ) (hF : ∀ q, 0 ≤ F q)
    (K : ℝ) (hK : 0 ≤ K)
    (hslot : ∀ j : Fin x.t, ∀ s a r c (A : List x.V) y,
      j.val ∈ P2cx.pivots x w r c → A ∈ SCGeom.armsTo (P2cx.backbone x w) j.val r y →
      ∑ q ∈ (D4.atSlot L x w j.val j.val none s).toFinset.filter (fun q =>
        D4.tagOf x q.1 = some a ∧ q.1.legs = [A.map ConcreteC.vEnc]), F q ≤ K * P2cx.allowance d r c)
    (a : Key x.V) :
    incoming x (demandMenu L x w) id F a ≤ d * K := by
  refine G4.column_bare hd x w _ _ F hw hF a (by positivity) ?_ ?_
  · intro q hq ha
    obtain ⟨⟨j,s,hq⟩,_⟩ := (mem_demandMenu L x w).mp hq
    exact G4.slot_pin_bare hw j.isLt.le hq ha
  intro i r c A y hi hA
  let T (s : Fin d) := (D4.atSlot L x w i i none s).toFinset.filter (fun q =>
    D4.tagOf x q.1 = some a ∧ q.1.legs = [A.map ConcreteC.vEnc])
  have hT : G4.through x (demandMenu L x w) id a i A ⊆ univ.biUnion T := by
    intro q hq
    obtain ⟨hm,ht,hp,hl⟩ := mem_filter.mp hq
    obtain ⟨⟨j,s,hj⟩,_⟩ := (mem_demandMenu L x w).mp hm
    have he := (S3w.atSlot_facts hj).2.2.1.symm.trans hp
    rw [he] at hj
    exact mem_biUnion.mpr ⟨s,mem_univ _,mem_filter.mpr ⟨List.mem_toFinset.mpr hj,ht,hl⟩⟩
  by_cases hn : i < x.t
  · refine (sum_le_sum_of_subset_of_nonneg hT (fun q _ _ => hF q)).trans ?_
    refine (SCArms.N.geo_cnt_sum_biUnion_le _ T F hF).trans ?_
    refine (sum_le_sum (s := univ) fun s _ => hslot ⟨i,hn⟩ s a r c A y hi hA).trans_eq ?_
    simp [mul_assoc]
  have he : G4.through x (demandMenu L x w) id a i A = ∅ := by
    refine eq_empty_of_forall_notMem fun q hq => ?_
    obtain ⟨hm,_,hp,_⟩ := mem_filter.mp hq
    obtain ⟨⟨j,s,hj⟩,_⟩ := (mem_demandMenu L x w).mp hm
    exact hn (((S3w.atSlot_facts hj).2.2.1.symm.trans hp) ▸ j.isLt)
  rw [he,sum_empty]
  exact mul_nonneg (by positivity) (P2cx.allowance_nonneg hd r c)

theorem demand_column (hd : 2 ≤ d) (hw : x.P.live w)
    (F : D4.Inc d → ℝ) (hF : ∀ q, 0 ≤ F q)
    (K : ℝ) (hK : 0 ≤ K)
    (hslot : ∀ j : Fin x.t, ∀ s a r c (A : List x.V) y,
      j.val ∈ P2cx.pivots x w r c → A ∈ SCGeom.armsTo (P2cx.backbone x w) j.val r y →
      ∑ q ∈ (D4.atSlot L x w j.val j.val none s).toFinset.filter (fun q =>
        D4.tagOf x q.1 = some a ∧ q.1.legs = [A.map ConcreteC.vEnc]), F q ≤ K * P2cx.allowance d r c)
    (a : Key x.V) :
    incoming x (demandMenu L x w) id F a ≤ d * K := by
  exact demand_column_bare L x w hd ((SC.KID.bare_path_simple x.P w).1 hw) F hF K hK hslot a

theorem demand_count (j : ℕ) (start : Option ℕ) (y r : D4.Inc d)
    (hd : D4.demand r.1 = true) :
    ((wireMenu L x w j start y r).card : ℝ) ≤
      rate x (wireDecls L x w j start y) r := by
  have hm : r.1.ch ≠ .mat := by intro he; simp [D4.demand,he] at hd
  rw [wireMenu,if_neg hm,arrows_demand hd]
  cases ht : D4.tagOf x r.1 with
  | none => simpa only [List.toFinset_nil,card_empty,Nat.cast_zero] using
      rate_nn x (wireDecls L x w j start y) r
  | some a =>
    have hh (ds : List (D4.Declaration x.V)) :
        (ds.filterMap (D4.land x w r a)).length ≤ (targets x ds r).length := by
      rw [targets,if_pos hd,List.length_map]
      induction ds with
      | nil => simp
      | cons D ds ih =>
        cases hD : D4.land x w r a D with
        | none =>
          by_cases ha : accepts x r D
          · simpa [hD,ha] using ih.trans (Nat.le_succ _)
          simpa [hD,ha] using ih
        | some q =>
          obtain ⟨hown,f,n,hf,hfa,-⟩ := land_some hD
          have hA : accepts x r D := ⟨hown,a,mem_biUnion.mpr ⟨f.tags,
            List.mem_toFinset.mpr (List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx hf)),hfa⟩,ht⟩
          simpa [hD,hA] using ih
    exact Nat.cast_le.mpr ((List.toFinset_card_le _).trans (hh _))

theorem wire_row_bound (j : ℕ) (start : Option ℕ) (y r : D4.Inc d)
    (hr : r ∈ demandMenu L x w) {B : ℝ} (hB : 0 ≤ B)
    {F : D4.Inc d → ℝ} (hF : ∀ q, 0 ≤ F q)
    (W : D4.Inc d → ℝ)
    (hrow : ∀ q, q.1.ch = .phys ∨ q.1.ch = .aux → W q ≤ B * F (unw q)) :
    ∑ q ∈ wireMenu L x w j start y r, W q ≤
      B * (F r * rate x (wireDecls L x w j start y) r) := by
  obtain ⟨⟨j',s,hs⟩,hd⟩ := (mem_demandMenu L x w).mp hr
  have hf := (S3w.atSlot_facts hs).2.2.2.2
  have hu := unw_eq_self hf.tgt hf.decl hf.wit hf.out hf.rcv
  have hm : r.1.ch ≠ .mat := by intro he; simp [D4.demand,he] at hd
  have hh (q : D4.Inc d) (hq : q ∈ wireMenu L x w j start y r) : W q ≤ B * F r := by
    rw [wireMenu,if_neg hm,List.mem_toFinset] at hq
    have he := (unw_arrow hq).trans hu
    have hq' : q.1.ch = .phys ∨ q.1.ch = .aux := by
      have hh : (unw q).1.ch = r.1.ch := congrArg (fun z : D4.Inc d => z.1.ch) he
      change q.1.ch = r.1.ch at hh
      rw [hh]
      cases hc : r.1.ch <;> simp [D4.demand,hc] at hd ⊢
    exact (hrow q hq').trans_eq (by rw [he])
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm _ (B * F r),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (demand_count L x w j start y r hd) (mul_nonneg hB (hF r))

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
