import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_B1_cx_Assembly
import CritFPTAS.CA1V2_P22K_A2_1_cx_Landing
import CritFPTAS.CA1V2_P22K_A2_1_cx_Cover
import CritFPTAS.CA1V2_P22K_A2_1_cx_Cutoff
import CritFPTAS.CA1V2_P22K_A2_1_cx_Witness
import CritFPTAS.CA1V2_P22K_B1_cx_Closure
import CritFPTAS.CA1V2_P22K_A2_1_cx_Price
import CritFPTAS.CA1V2_P22K_A2_1_cx_Replay
import CritFPTAS.CA1V2_P22K_A2_1_cx_Tiers
import CritFPTAS.CA1V2_P22K_A2_1_cx_Near
import CritFPTAS.CA1V2_P22K_A2_1_cx_Marks
import CritFPTAS.CA1V2_P7_alt_agy_Filters
import CritFPTAS.CA1V2_P7K_S4_c_OtherRows
import CritFPTAS.SCShortN_cancel_join
import CritFPTAS.SCShortN_witness_cap

/-!
# Standalone issuance, P22K A2.1

The supporting modules handle permanent sites, transport of stamps, level
differences and wired contacts. This file treats the change term and
assembles all ticket branches for the selected plan. The connected cover,
the traversal and the base payload fit independently of the dictionary.
For every spelling the initial bits up to the width of the equal-or-cheaper
group fit. The frozen encoder always returns a canonical single-piece code
with a physical hit. Revision 7 orders the dictionary by price, so the
issuance theorem and the corresponding self-table assembly both follow.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi ConcreteD SCLevels
open private SCShort.armOf_spec from CritFPTAS.SCShortN_z2_col
open private SCShort.length_lt_mx_of_mem_nodes SCShort.length_le_mx_of_mem_leaves
  from CritFPTAS.SCShortN_z6_unswitched

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x} {i : D6.Index d x.t}
  {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {I : Part d x.t} {q : D4.Inc d}

section Change

/-- Pass from the two direction tests of the physical witness to a
nonnatural arm. Only the length of the cancelled walk is used. -/
theorem arm_cap (hw : x.P.live w) (hδ : L.block.deltaZ1 ≤ 1)
    {j o : ℕ} (hj : j ≤ x.t) (ho : o ≤ x.t) {A : List x.V}
    (ha : D8.nonnatural L x w j A (D6.vertex x w o)) :
    Geo3.aPlus x.P.GS (D6.vertex x w) x.t j ≤ ((2 * (A.length - 1) + 1 : ℕ) : ℕ∞) := by
  let bb := D6.vertex x w
  have hv := x.P.sdl_bareLive_of_live w hw
  have hb : SCLevels.IsBackbone x.P.GS bb x.t := by
    unfold bb
    rw [D6.vertex_eq x w hv]
    exact (ConcreteD.N.bb_backbone_proof x.P w hv).1
  obtain ⟨hne,hch,hnd,hh,hl,hpre,⟨l,he,hle⟩,h₁,h₂⟩ := ha
  have hA : A ≠ [] := by rintro rfl; simp at hl
  have ht := List.getLast?_eq_some_getLast hA
  rw [ht,Option.getD_some] at he h₁ h₂
  let B := (SCShort.cancelJoin A (D8.geodesic x (A.getLast hA) (bb o))).2
  have hnon : B ≠ SCShort.bbSeg bb j o := by
    intro hB
    have hlen : B.length = (if j ≤ o then o-j+1 else j-o+1) := by
      rw [hB]
      unfold SCShort.bbSeg
      split <;> simp
    by_cases hjo : j ≤ o
    · rw [if_pos hjo] at hlen
      have heq : j + (B.length - 1) = o := by omega
      apply h₂ (show j + (B.length - 1) ≤ x.t by omega)
      change B = SCShort.bbSeg bb j (j + (B.length - 1))
      rw [heq,hB]
    · rw [if_neg hjo] at hlen
      have heq : j - (B.length - 1) = o := by omega
      apply h₁ (show B.length - 1 ≤ j by omega)
      change B = SCShort.bbSeg bb j (j - (B.length - 1))
      rw [heq,hB]
  have harm : SCShort.IsNonNatArm x.P.GS bb (D8.geodesic x) 1 0 j o A := by
    refine ⟨fun h => hne (congrArg bb h),⟨hA,hch⟩,hnd,hh,hl,hpre,_,l,ht,he,?_,hnon⟩
    simpa only [one_mul,Nat.cast_zero,add_zero] using
      hle.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ)
  have hc := (SCShort.witness_cap_proof SCShort.cancel_join_proof x.P.GS bb x.t hb
    (D8.geodesic x) (P7.altAgy.geodesic_isGeoMap x) 1 0 j o (A.length-1) A
    one_pos le_rfl hj ho (by omega) (by omega) harm).1
  exact hc

theorem change_cap (hw : x.P.live w) (hδ : L.block.deltaZ1 ≤ 1)
    (hj : q.1.pos ≤ x.t) (ht : q.1.term = .z4) (hb : 1 ≤ L.block.Bbuf)
    (h : D8.possible L x ⟨w,I.recd,q,i⟩) :
    Geo3.aPlus x.P.GS (D6.vertex x w) x.t q.1.pos ≤ (D11.reach L I.recd q.1 : ℕ∞) := by
  let a : D8.Request x := ⟨w,I.recd,q,i⟩
  obtain ⟨z,hz,o,ho,A,hA,hn⟩ := h
  have hl := (SCShort.armOf_spec hA).1
  have hlen : z.length ≤ 1 + q.1.rho := by
    refine le_trans ?_ (P7.tree_height x a)
    rcases mem_union.mp hz with hn|hl
    · exact (SCShort.length_lt_mx_of_mem_nodes hn).le
    · exact SCShort.length_le_mx_of_mem_leaves hl
  refine (arm_cap hw hδ hj (Nat.le_of_lt_succ (mem_range.mp ho)) hn).trans
    (ENat.natCast_le_natCast.mpr ?_)
  simp only [D11.reach,ht]
  omega

/-- Reserve enough room for both the low comparison range and the full
positive cap claim. The two contributions enter the reach by maximum. -/
def RadiusOK (L : Plan d) : Prop :=
  1 ≤ L.block.Bbuf ∧ L.block.Bbuf+4 ≤ L.stepRadius ∧
  6 * L.M + D4.firstLevel L ≤ L.stepRadius

theorem radius_selected (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    RadiusOK (plan hd Q ε h) := by
  have hdpos := (ConcreteCA1.L.paramOK_T hd (D0.early_pos hd h)).1
  have hdle : ConcreteCA1.L.deltaT d (D0.early hd ε) ≤ 1 / 4 :=
    (min_le_right _ _).trans (by norm_num [ConcreteCA1.L.gammaT,ConcreteCA1.L.CmT])
  have hs : 4 ≤ D0.slope hd ε := by
    have h4 : (4 : ℝ) ≤ (D0.slope hd ε : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      rw [le_div_iff₀ hdpos]
      linarith
    exact_mod_cast h4
  have hrad : 6 * (D0.margin hd ε + 1) ≤ D0.radius hd ε := by
    unfold D0.radius
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have hm : (D0.layout hd ε).Bbuf + 4 ≤ D0.margin hd ε := by
    unfold D0.margin D0.lengthPrice D0.padding
    omega
  refine ⟨?_,le_trans hm (by change D0.margin hd ε ≤ D0.radius hd ε; omega),?_⟩
  · change 1 ≤ D0.buffer d (D0.small hd ε)
    unfold D0.buffer D0.disp
    omega
  · unfold D4.firstLevel
    rw [dif_pos hd]
    change 6 * D0.stopSlope hd + (D0.firstTest hd + D0.padding hd ε) ≤ D0.radius hd ε
    unfold D0.margin D0.lengthPrice at hrad
    omega

theorem Occurs.low_budget (h : Occurs Q w ρ u r I q i) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hs : RadiusOK L) : D4.lowRange L q.1 ≤ budget r := by
  let z := max 1 (D8.zGrade r.parts)
  have hc : q.1.kappa ≤ z := (Nat.le_add_left _ _).trans
    ((h.cost hR hg).trans (le_max_right _ _))
  have hz : 1 ≤ z := le_max_left _ _
  have he : 1 + SCStops.gOf 3 (q.1.traj + (q.1.alt.map Prod.fst).getD 0) ≤ 6 * z := by
    unfold RowD.kappa at hc
    unfold SCStops.gOf
    cases ht : q.1.alt with
    | none => simp only [ht,Option.map_none,Option.getD_none] at hc ⊢; omega
    | some t =>
      rcases t with ⟨k,b⟩
      simp only [ht,Option.map_some,Option.getD_some] at hc ⊢
      omega
  unfold D4.lowRange SCStops.Ng
  refine le_trans ?_ (Nat.mul_le_mul_right z hs.2.2)
  rw [Nat.add_mul, mul_comm 6, mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ he) (Nat.le_mul_of_pos_right _ hz)

theorem Occurs.change (h : Occurs Q w ρ u r I q i) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hs : RadiusOK L) (hδ : L.block.deltaZ1 ≤ 1) (ht : q.1.term = .z4) :
    Found w r (D10.observe L p x u.fixed) := by
  classical
  obtain ⟨v,hv⟩ := h.value
  have hpos := Dictionary.row_pos L p x w hR hg _ (Contour.record_data p x L w r h.record).1
    I h.part q h.row
  have hposs : D8.possible L x ⟨w,I.recd,q,i⟩ := by
    by_contra hn
    simp [D8.row,h.index,ht,D8.deformation,hn] at hv
  have hpay : 2 * (q.1.rho+1) + L.block.Bbuf + 2 ≤ budget r := by
    let z := max 1 (D8.zGrade r.parts)
    have hz : 1 ≤ z := le_max_left _ _
    have hc : q.1.kappa ≤ z := (Nat.le_add_left _ _).trans
      ((h.cost hR hg).trans (le_max_right _ _))
    simp only [RowD.kappa,ht] at hc
    have hb := Nat.le_mul_of_pos_right L.block.Bbuf hz
    refine le_trans ?_ (Nat.mul_le_mul_right z hs.2.1)
    rw [Nat.add_mul]
    omega
  have hlo := h.low_budget hR hg hs
  refine h.found (.inl ⟨?_,change_cap h.live hδ hpos ht hs.1 hposs⟩)
  simp only [D11.reach,ht,reduceCtorEq,decide_false,Bool.and_false,Bool.false_eq_true,if_false]
  split <;> omega

end Change

section Low

/-- At full depth the one-sided and two-sided caps coincide. Thus a
nonzero low term must already have encountered a geometric cap. -/
theorem low_early (A : ℕ → ℂ) (R N ℓ : ℕ) (H F : ℕ∞)
    (hne : (SC.KID.RowSplitKind.u2 A (Probe3LEVELS.rhoCap R H F)
      (min (R : ℕ∞) H).toNat ℓ N R).termVal 0 .u2lo ≠ 0) :
    Probe3LEVELS.rhoCap R H F < N ∧ Probe3LEVELS.rhoCap R H F < R := by
  simp only [SC.KID.RowSplitKind.termVal] at hne
  split at hne
  · rename_i h
    refine ⟨h,?_⟩
    by_contra! hR
    have he := le_antisymm (Probe3LEVELS.rhoCap_le R H F) hR
    have hH : (R : ℕ∞) ≤ H := by
      have ht : min (R : ℕ∞) (min H F) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top R) (min_le_left _ _)
      conv_lhs => rw [← he]
      unfold Probe3LEVELS.rhoCap
      rw [ENat.natCast_toNat ht]
      exact (min_le_right _ _).trans (min_le_left _ _)
    rw [he] at h
    rw [min_eq_left hH,ENat.toNat_natCast,if_pos h,he,sub_self] at hne
    contradiction
  · contradiction

theorem Occurs.low (h : Occurs Q w ρ u r I q i) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hs : RadiusOK L) (hm : 1 ≤ L.Cm) (hp : 1 ≤ L.Cp)
    (hf : q.1.ch ≠ .fore) (hj : q.1.ch ≠ .stop) (ht : q.1.term = .u2lo) :
    Found w r (D10.observe L p x u.fixed) := by
  let a := D6.observed x L p u.fixed.1
  let rp := D6.actual x w L a.status
  let k := D6.cap x w L rp i
  let g := SCStops.gOf 3 (q.1.traj + (q.1.alt.map Prod.fst).getD 0)
  let ℓ := D8.first L p x w u.fixed i g (rp.F.R i) (g + L.block.Dc)
  let A := fun n => D8.atDepth L p x w u.fixed I.recd q.1 i n none
  have hv := h.before (by simp [ht])
  have hpos := Dictionary.row_pos L p x w hR hg _ (Contour.record_data p x L w r h.record).1
    I h.part q h.row
  have hne : (if rp.short i then 0 else
      (SC.KID.RowSplitKind.u2 A k
        (min (rp.F.R i : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm q.1.pos)).toNat ℓ
        (D4.lowRange L q.1) (rp.F.R i)).termVal 0 .u2lo) ≠ 0 := by
    cases hc : q.1.ch <;> first
      | contradiction
      | simpa [D8.before,hc,ht] using hv
  rw [show (min (rp.F.R i : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm q.1.pos)).toNat =
      (min (rp.F.R i : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm (rp.F.pos i))).toNat from by
        by_cases hR' : 0 < rp.F.R i
        · have he : rp.F.pos i = q.1.pos :=
            (position hR').trans (segment hR hg h.record h.part h.row h.index).2
          rw [he]
        · simp [Nat.eq_zero_of_not_pos hR']] at hne
  split at hne
  · contradiction
  obtain ⟨hk,hk'⟩ : k < D4.lowRange L q.1 ∧ k < rp.F.R i :=
    low_early A (rp.F.R i) (D4.lowRange L q.1) ℓ _ _ hne
  have he : rp.F.pos i = q.1.pos :=
    (position hk').trans (segment hR hg h.record h.part h.row h.index).2
  have hc : Geo3.rhoN4 x.P.GS (D6.vertex x w) (rp.F.R i) L.Cm L.Cp x.t (rp.F.pos i) ≤ k :=
    le_rfl
  rw [he,Geo3.rhoN4,Probe3LEVELS.rhoCap_le_iff _ _ hk'] at hc
  have hr : D11.reach L I.recd q.1 = max q.1.qry (D4.lowRange L q.1) := by
    cases hch : q.1.ch <;> first
      | contradiction
      | simp [D11.reach,D4.short,ht,D4.testAt,hch]
  have hq : q.1.qry ≤ budget r := by
    have hc := h.cost hR hg
    simp only [RowD.kappa,ht] at hc
    have h1 : 1 ≤ L.stepRadius := by have := hs.2.1; omega
    exact le_trans (show q.1.qry ≤ D8.zGrade r.parts by omega)
      ((le_max_right 1 _).trans (Nat.le_mul_of_pos_left _ h1))
  refine h.geometric (by rw [hr]; exact max_le hq (h.low_budget hR hg hs)) (k := k)
    ?_ (by rw [hr]; exact hk.le.trans (le_max_right _ _))
  rcases hc with hc|hc
  · exact plus_of_minus hpos ((capH_ge hm _).trans hc)
  · exact (capH_ge hp _).trans hc

end Low

section Residuals

theorem actual_root {j : D6.Window d x.t} {t : D6.Label d}
    (ht : D6.physical x w (.inl j) = some t) :
    ∃ z, D4.slotRoot x w t.1 t.2 = some z := by
  classical
  have hh := (P7K.S4c.request_some x w (pw := j) ht).2.2.1
  obtain ⟨z,hz,_⟩ := (mem_filter.mp hh).2.2.2
  exact ⟨z,hz⟩

theorem Occurs.of_short (h : Occurs Q w ρ u r I q i) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hs : 1 ≤ L.stepRadius) (ht : D6.short x w L i (D6.physical x w i)) :
    Found w r (D10.observe L p x u.fixed) := by
  cases i with
  | inr => contradiction
  | inl j =>
    cases he : D6.physical x w (.inl j) with
    | none => rw [he] at ht; contradiction
    | some t =>
      obtain ⟨z,hz⟩ := actual_root he
      exact h.short hR hg hs he (by simp [hz]) ht

/-- If the short flag is off, the only remaining J term is a real
side window whose N2 weight has saturated before truncation. -/
def Saturated (L : Plan d) (x : Instc d) (w : Word d x.t) (i : D6.Index d x.t) : Prop :=
  ∃ (j : D6.Window d x.t) (t : D6.Label d) (z : x.V),
    i = .inl j ∧ D6.physical x w i = some t ∧ D4.slotRoot x w t.1 t.2 = some z ∧
    1 ≤ D6.originalWeight x z + D6.markSum x w i t ∧
    D6.shortScale L * (1+i.len) < D4.depth x w t.1 t.2

theorem Occurs.saturated (h : Occurs Q w ρ u r I q i)
    (hf : q.1.ch = .fore) (ht : q.1.term = .shortJ)
    (hs : D6.short x w L i (D6.physical x w i) = false) : Saturated L x w i := by
  classical
  have hv := h.before (by simp [ht])
  let a := D6.observed x L p u.fixed.1
  have hne : D6.shortJ x w L a i ≠ 0 := by
    intro hn
    apply hv
    change D6.shortJ x w L (D6.observed x L p u.fixed.1) i = 0 at hn
    simp [D8.before,hf,ht,hn]
  unfold D6.shortJ at hne
  split at hne
  · rename_i he
    cases i with
    | inr => contradiction
    | inl j =>
      cases hphys : D6.physical x w (.inl j) with
      | none => simp [D6.forecast,D6.atDepth,hphys] at hne
      | some t =>
        obtain ⟨z,hz⟩ := actual_root hphys
        change ((decide (D6.weight x w (.inl j) (D6.physical x w (.inl j)) = 1)) ||
          D6.short x w L (.inl j) (D6.physical x w (.inl j))) = true at he
        rw [hs,Bool.or_false] at he
        have hwt := of_decide_eq_true he
        rw [hphys] at hwt hs
        refine ⟨j,t,z,rfl,hphys,hz,?_,?_⟩
        · simpa [D6.weight,hz] using hwt
        · simpa [D6.short] using hs
  · contradiction

/-- Freeze the outstanding local implications at the actual draw. These
ask for a positive witness only, before transporting it or paying for a code. -/
def Residual (P : ∀ {d : ℕ}, Plan d → (x : Instc d) → Word d x.t → RowD →
    D6.Index d x.t → Prop) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (r : D11.Record (plan hd Q ε h) p x) (I : Part d x.t) (q : D4.Inc d) (i : D6.Index d x.t),
      Occurs Q w ρ u r I q i → D6.short x w (plan hd Q ε h) i (D6.physical x w i) = false →
      P (plan hd Q ε h) x w q.1 i → Found w r (D10.observe (plan hd Q ε h) p x u.fixed)

def MarkedForecast : Prop :=
  Residual (fun L x w t i => t.ch = .fore ∧ t.term = .shortJ ∧ Saturated L x w i)

def StaticContact : Prop :=
  Residual (fun _ _ _ t _ => t.ch ≠ .fore ∧ t.ch ≠ .stop ∧ t.term = .static)

end Residuals

section Marked

/-- Every pivot in the terminal window participates in the permanent-site
test. This excludes equality of two different side labels and contact of
a side with a pivot in the natural segment. -/
theorem Occurs.window_clean (h : Occurs Q w ρ u r I q i) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (k : ℕ) (hl : i.st ≤ k) (hu : k < i.st+i.len) : Clean x w k := by
  classical
  let A : D8.Request x := ⟨w,I.recd,q,i⟩
  have hc := A1.P2.coverLocalAll L p x w r hR hg h.record I h.part
  have ho := hc.term
  have he : I.recd.base.term.e ≤ x.t := hc.last
  have hb : I.recd.base.first ≤ k ∧ k ≤ I.recd.base.term.e := by
    cases hn : q.2.nm with
    | none =>
      obtain ⟨j,s,eq,_⟩ := P7.directional_index x A h.index hn
      change i = .inr (j,s) at eq
      rw [eq] at hl hu
      simp only [Idx13.len,Idx13.st] at hl hu
      omega
    | some n =>
      obtain ⟨j,eq,hs,hlen,_⟩ := P7.ordinary_index x A h.index
        (show q.2.nm.isSome by simp [hn])
      change i = .inl j at eq
      change j.1.val = I.recd.base.term.s at hs
      change j.2.1.val = I.recd.base.term.e + 1 - I.recd.base.term.s at hlen
      rw [eq] at hl hu
      simp only [Idx13.len,Idx13.st] at hl hu
      omega
  have ht := hb.2.trans he
  have hm : k ∈ D11.raw L x I := by
    refine mem_union_right _ (mem_inter.mpr
      ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ ?_)),
        mem_range.mpr (Nat.lt_succ_of_le ht)⟩)
    simp only [IRec.pad,padIv,mem_Icc,ell0]
    change _ ∧ k ≤ I.recd.base.last + L.block.g - 1
    unfold IRec.last
    omega
  intro l hlt hid
  refine h.clear ⟨k,SCB25.mem_permBare_of_ident x.P w ht hlt hid,mem_biUnion.mpr
    ⟨k,mem_union_left _ (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨I,h.part,mem_toList.mpr hm⟩)),?_⟩⟩
  exact mem_Icc.mpr ⟨Nat.sub_le _ _,le_min ht (Nat.le_add_right _ _)⟩

theorem short_scale (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    97 ≤ D6.shortScale (plan hd Q ε h) ∧
      2 * D6.shortScale (plan hd Q ε h) ≤ (plan hd Q ε h).stepRadius := by
  have hdpos := (ConcreteCA1.L.paramOK_T hd (D0.early_pos hd h)).1
  have hdle : ConcreteCA1.L.deltaT d (D0.early hd ε) ≤ 1 / 10 :=
    (min_le_right _ _).trans (by norm_num [ConcreteCA1.L.gammaT,ConcreteCA1.L.CmT])
  have hs : 10 ≤ D0.slope hd ε := by
    have h10 : (10 : ℝ) ≤ (D0.slope hd ε : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      rw [le_div_iff₀ hdpos]
      linarith
    exact_mod_cast h10
  have hrad : 16 * (D0.margin hd ε + 1) ≤ D0.radius hd ε := by
    unfold D0.radius
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have hsite : D0.roles d + 1 ≤ D0.sitePrice d (D0.small hd ε) := by
    unfold D0.sitePrice
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hcap := D0.cap_ge hd ε
  have hshort : D6.shortScale (plan hd Q ε h) =
      97 + 8 * (D0.neighbourGap hd + D0.firstTest hd + d + 1) := by
    unfold D6.shortScale plan ConcreteCA1.L.CmT
    rw [dif_pos hd]
  rw [hshort]
  refine ⟨by omega,?_⟩
  change _ ≤ D0.radius hd ε
  unfold D0.margin D0.lengthPrice D0.padding at hrad
  unfold D0.roles at hsite
  omega

theorem markedForecast_proof : MarkedForecast := by
  intro d m hd Q ε h p x hx w ρ u r I q i H _ Hf
  obtain ⟨hf,ht,j,t,z,rfl,hphys,hroot,hwt,hdepth⟩ := Hf
  let L := plan hd Q ε h
  let i : D6.Index d x.t := .inl j
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hs := short_scale hd Q ε h
  have hseg := segment hx.1 hg H.record H.part H.row H.index
  have he := (phys_pos hphys).trans hseg.2
  have hreq := P7K.S4c.request_some x w (pw := j) hphys
  have hsides := hreq.2.2.1
  have hj : t.1 < x.t := hreq.2.2.2.1
  have h1 : 1 ≤ x.t := by omega
  have hlong : 1 < D4.depth x w t.1 t.2 :=
    lt_of_le_of_lt (le_trans (by decide : 1 ≤ 97)
      (hs.1.trans (Nat.le_mul_of_pos_right _ (show 0 < 1 + i.len by omega)))) hdepth
  obtain ⟨γ,hγ,hsh,hcomp⟩ := shallow_comparison hd H.live h1 (i := i) (a := t)
    hsides hroot hwt hlong
  have hal : i.st ≤ t.1 := by rw [hreq.1]; exact Nat.le_add_right _ _
  have har : t.1 < i.st + i.len := by
    rw [hreq.1]
    exact Nat.add_lt_add_left hreq.2.2.2.2 _
  have hclean := H.window_clean hx.1 hg
  have hb := branch (a := t) hd H.live h1 hj.le hsides hroot (hclean _ hal har)
  have hit : i.st+i.len ≤ x.t+1 := hseg.1.valid.2.1
  have hreach : D11.reach L I.recd q.1 = D6.shortScale L * (1+I.recd.base.term.span) := by
    simp [D11.reach,ht,D4.short,hf]
  have hpay : D11.reach L I.recd q.1 ≤ budget r := by
    let n := max 1 (D8.zGrade r.parts)
    have hle : I.recd.base.term.span ≤ n := (Nat.le_add_right _ _).trans
      ((H.cost hx.1 hg).trans (le_max_right _ _))
    have hn : 1 ≤ n := le_max_left _ _
    rw [hreach]
    refine le_trans ?_ (Nat.mul_le_mul_right n hs.2)
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hsz : 2*i.len+22 ≤ D11.reach L I.recd q.1 := by
    rw [hreach]
    have hl : i.len ≤ I.recd.base.term.span := H.length
    exact le_trans (by omega) (Nat.mul_le_mul_right (1+I.recd.base.term.span) hs.1)
  have hcap := comparison_cap hd H.live h1 hb hal har hit hclean hγ hsh hcomp hsz
  rw [he] at hcap
  exact H.found (.inl ⟨hpay,hcap⟩)

end Marked

/-- No other coefficient can occur on the three output channels. -/
theorem Occurs.output (h : Occurs Q w ρ u r I q i)
    (hf : q.1.ch ≠ .fore) (hj : q.1.ch ≠ .stop) (hz : q.1.term ≠ .z4) :
    q.1.term = .static ∨ q.1.term = .u2lo ∨ ∃ k, q.1.term = .u2hi k := by
  have hv := h.before hz
  cases ht : q.1.term with
  | static => exact .inl rfl
  | u2lo => exact .inr (.inl rfl)
  | u2hi k => exact .inr (.inr ⟨k,rfl⟩)
  | z4 => contradiction
  | _ =>
    exfalso
    apply hv
    cases hc : q.1.ch <;> first
      | contradiction
      | simp [D8.before,hc,ht,SC.KID.RowSplitKind.termVal]

theorem Occurs.of_contact (h : Occurs Q w ρ u r I q i)
    (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hs : RadiusOK L)
    (hscale : 2 * D6.shortScale L ≤ L.stepRadius) (hM : 4 ≤ L.M)
    (hdc : L.block.Dc ≤ L.block.Bbuf)
    (hshort : D4.short q.1 = true) (ht : q.1.term = .static)
    (hc : Contact L.block x w q.1) : Found w r (D10.observe L p x u.fixed) := by
  have hr : D11.reach L I.recd q.1 = max (D4.lowRange L q.1)
      (D6.shortScale L * (1 + I.recd.base.term.span)) := by
    simp [D11.reach,hshort,ht,D4.testAt]
  have hpay : D11.reach L I.recd q.1 ≤ budget r := by
    rw [hr]
    refine max_le (h.low_budget hR hg hs) ?_
    let n := max 1 (D8.zGrade r.parts)
    have hle : I.recd.base.term.span ≤ n := (Nat.le_add_right _ _).trans
      ((h.cost hR hg).trans (le_max_right _ _))
    have hn : 1 ≤ n := le_max_left _ _
    refine le_trans ?_ (Nat.mul_le_mul_right n hscale)
    rw [mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hpos := Dictionary.row_pos L p x w hR hg _ (Contour.record_data p x L w r h.record).1
    I h.part q h.row
  refine h.found (.inl ⟨hpay,hc.cap h.live hpos ?_⟩)
  rw [hr]
  refine le_trans ?_ (le_max_left _ _)
  unfold D4.lowRange SCStops.Ng
  refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hM) _)
  unfold SCStops.gOf D4.firstLevel
  omega

/-- Switch to the output row with the greatest number of distinct edges.
A correction there has its own ticket. Otherwise the contact is short
enough to pay for both prefixes from this one row. -/
theorem static_of_scalar (hs : ScalarLanding) : StaticContact := by
  intro d m hd Q ε h p x hx w ρ u r I q i H _ HS
  obtain ⟨hf,hj,_⟩ := HS
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hshort : D4.short q.1 = true := by
    cases he : q.1.ch <;> first | contradiction | simp [D4.short,he]
  obtain ⟨P,hP,y,hy,hsy,hmax⟩ := largest H.part H.row hshort
  have hact : y.1.isStatic ≠ true := by
    cases he : y.1.ch <;> simp [RowD.isStatic,D4.short,he] at hsy ⊢
  obtain ⟨z,hz⟩ := row_value hP hy H.nonzero
  cases hind : D6.index x P.recd y with
  | none => simp [D8.row,hind] at hz
  | some j =>
    have Y : Occurs Q w ρ u r P y j :=
      ⟨H.live,H.record,H.kept,H.nonzero,H.clear,H.limit,hP,hy,hact,hind,z,hz⟩
    have hrad := radius_selected hd Q ε h
    have hstep : 2 ≤ L.stepRadius :=
      (show 2 ≤ L.block.Bbuf + 4 by omega).trans hrad.2.1
    have h1 : 1 ≤ L.stepRadius := by omega
    have hm : 1 ≤ L.Cm := by change 1 ≤ ConcreteCA1.L.CmT; decide
    have hp : 1 ≤ L.Cp := le_trans (by decide : 1 ≤ 97) (D0.cap_ge hd ε)
    have hyf : y.1.ch ≠ .fore := by intro he; simp [D4.short,he] at hsy
    have hys : y.1.ch ≠ .stop := by intro he; simp [D4.short,he] at hsy
    cases hsh : D6.short x w L j (D6.physical x w j) with
    | true => exact Y.of_short hx.1 hg h1 hsh
    | false =>
      by_cases hchg : y.1.term = .z4
      · exact Y.change hx.1 hg hrad (P7.delta_le hd Q ε h) hchg
      rcases Y.output hyf hys hchg with ht|ht|⟨k,ht⟩
      · have hdc : L.block.Dc ≤ L.block.Bbuf :=
          by
            change D0.disp d (D0.small hd ε) ≤ D0.buffer d (D0.small hd ε)
            unfold D0.buffer
            omega
        refine Y.of_contact hx.1 hg hrad (short_scale hd Q ε h).2 (D0.stopSlope_ge hd)
          hdc hsy ht ?_
        have hpl := A1.P2.placement_of_records L p x H.record
        by_cases hmat : y.1.ch = .mat
        · exact matrix_contact hpl hP hy hmat hmax
            (Contour.record_data p x L w r H.record).1 hx.1 hg
        have hdem : D4.demand y.1 = true := by
          cases he : y.1.ch <;> first | contradiction | simp [D4.demand,he]
        exact hs hd Q ε h p x hx w ρ u r P y j Y hsh hmax hdem ht
      · exact Y.low hx.1 hg hrad hm hp hyf hys ht
      · exact Y.high hx.1 hg hd (slope_selected hd Q ε h) hstep hm hp hyf hys ht

theorem trigger_of_residuals (hj : MarkedForecast) (hc : StaticContact) :
    Trigger (fun _ => True) := by
  intro d m hd Q ε h p x hx w ρ u r I q i H _
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hrad := radius_selected hd Q ε h
  have hsl := slope_selected hd Q ε h
  have hs : 2 ≤ L.stepRadius := (show 2 ≤ L.block.Bbuf + 4 by omega).trans hrad.2.1
  have hs' : 1 ≤ L.stepRadius := by omega
  have hm : 1 ≤ L.Cm := by change 1 ≤ ConcreteCA1.L.CmT; decide
  have hp : 1 ≤ L.Cp := le_trans (by decide : 1 ≤ 97) (D0.cap_ge hd ε)
  cases hsh : D6.short x w L i (D6.physical x w i) with
  | true => exact H.of_short hx.1 hg hs' hsh
  | false =>
    by_cases hz : q.1.term = .z4
    · exact H.change hx.1 hg hrad (P7.delta_le hd Q ε h) hz
    have hv := H.before hz
    by_cases hf : q.1.ch = .fore
    · cases ht : q.1.term with
      | static => exact (H.not_static (.inl hf) ht).elim
      | n16A k => exact H.unshifted hx.1 hg hs' hm hp hf (.inl ht)
      | n16E k => exact H.unshifted hx.1 hg hs' hm hp hf (.inr ht)
      | shortJ =>
        exact hj hd Q ε h p x hx w ρ u r I q i H hsh ⟨hf,ht,H.saturated hf ht hsh⟩
      | _ => simp [D8.before,hf,ht] at hv
    by_cases ht : q.1.ch = .stop
    · cases he : q.1.term with
      | static => exact (H.not_static (.inr ht) he).elim
      | u4E g k => exact H.stopped hx.1 hg hd hsl hs hm hp ht he
      | _ => simp [D8.before,ht,he] at hv
    rcases H.output hf ht hz with he|he|⟨k,he⟩
    · exact hc hd Q ε h p x hx w ρ u r I q i H hsh ⟨hf,ht,he⟩
    · exact H.low hx.1 hg hrad hm hp hf ht he
    · exact H.high hx.1 hg hd hsl hs hm hp hf ht he

end CritFPTAS.CA1V2J.P22.K.A2.CX

namespace CritFPTAS.CA1V2J.P22.K.A2.CX

section LargeGroups

open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open B1.CX (windowCost)
open private B1.CX.sum_bound from CritFPTAS.CA1V2_P22K_B1_cx
open scoped Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x}

/-- Within the exceptional tests remove all tests with at most a fixed
fraction of one unit of charge in their rank field. -/
def large (w : Word d x.t) (r : D11.Record L p x) :=
  (exceptions w r).filter fun z => decide (L.charge < 8192 * longBits L p x z.1)

def largeCost (w : Word d x.t) (r : D11.Record L p x) :=
  ((large w r).map fun z => longBits L p x z.1).sum

theorem large_le (w : Word d x.t) (r : D11.Record L p x) :
    largeCost w r ≤ longCost w r := by
  unfold largeCost large exceptions longCost
  exact List.Sublist.sum_le_sum
    (((List.filter_sublist).trans List.filter_sublist).map _) (fun _ _ => Nat.zero_le _)

theorem largeCost_required (hA : A2_1) :
    Needed (fun {_} {_} {p} {x} w r => 4 * largeCost w r ≤ cutL p.CQ x.n x.s) := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
  exact (Nat.mul_le_mul_left 4 (large_le w r)).trans
    (longCost_required hA hd Q ε h p x hx w hw ρ u r hr hk hn)

private theorem remove_small (w : Word d x.t) (r : D11.Record L p x) :
    8192 * longCost w r ≤ 8192 * (26 * windowCost w r) +
      L.charge * (exceptions w r).length + 8192 * largeCost w r := by
  have hw := B1.CX.windows_le w r
  suffices 8192 * longCost w r ≤ 8192 * (26 * B1.CX.windowBits w r) +
      L.charge * (exceptions w r).length + 8192 * largeCost w r by omega
  unfold largeCost large exceptions longCost B1.CX.windowBits
  generalize D11.demands L p x w r = zs
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons]
    split
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one,List.filter_cons]
      split
      · simp only [List.map_cons,List.sum_cons]
        omega
      · rename_i hn
        have := le_of_not_gt (mt decide_eq_true hn)
        omega
    · rename_i hn
      have := le_of_not_gt (mt decide_eq_true hn)
      omega

section AtPlan
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

theorem large_width {r : D11.Record L₀ p x} {z : D11.Probe x.V × Bool}
    (hz : z ∈ large w r) : 3 * (L₀).block.Blast + 3 < z.1.radius := by
  have he := of_decide_eq_true (List.mem_filter.mp hz).2
  by_contra! hsmall
  let a := z.1
  have hball : (x.P.gsBall a.radius a.center).card ≤ 3 * d ^ a.radius := by
    apply le_trans _ (SCArms.N.geo_cnt_ball_card hd (fun u => x.P.GS_degree_le u) a.center a.radius)
    apply card_le_card
    intro u hu
    obtain ⟨l,hl⟩ := (x.P.mem_gsBall_iff _ _ _).mp hu
    exact SCArms.N.geo_cnt_mem_ball.mpr ((SimpleGraph.edist_le l).trans (by exact_mod_cast hl))
  let A := D0.margin hd ε + 1
  have ha : d ^ a.radius ≤ A := by
    have hD : d ^ a.radius ≤ (D0.layout hd ε).Dstar d :=
      by
        change _ ≤ d ^ (3 * (L₀).block.Blast + 3)
        exact Nat.pow_le_pow_right (by omega) hsmall
    unfold A D0.margin
    omega
  have hrank : (longSets L₀ p x a).card ≤ 2 ^ (3 * A) := by
    apply (long_le_rank L₀ p x a).trans
    refine (D11.testRank_le_card L₀ p x _ a).trans ?_
    exact (altKimi.probeGroup_card_le (L := L₀) (p := p) (x := x) a).trans
      (Nat.pow_le_pow_right (by decide) (hball.trans (Nat.mul_le_mul_left _ ha)))
  have hbits : longBits L₀ p x a ≤ 3 * A + 1 :=
    (Nat.digits_length_le_iff (by decide) _).mpr (lt_of_le_of_lt hrank
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  have hsq : 1 ≤ (d+2)^2 := Nat.succ_le_of_lt (by positivity)
  have hp : 4096 * (8192 * 1 * A * 1) ≤ (L₀).charge :=
    le_trans (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul (Nat.mul_le_mul_right A
      (Nat.mul_le_mul_left 8192 hsq)) (Nat.succ_pos (D0.lengthPrice hd ε))))
      (B2.RowsCX.contour_price hd Q ε h)
  change (L₀).charge < 8192 * longBits L₀ p x a at he
  have hpos : 0 < A := Nat.succ_pos _
  simp only [Nat.mul_one] at hp
  omega

theorem large_cost_of_count {r : D11.Record L₀ p x} (hx : OK (L₀).K ε p x)
    (hw : x.P.live w) (hr : r ∈ D11.records L₀ p x w)
    (hc : (large w r).length ≤ 5120) : 11 * largeCost w r ≤ cutL p.CQ x.n x.s := by
  have he (z : D11.Probe x.V × Bool) (hz : z ∈ large w r) :
      57344 * longBits L₀ p x z.1 ≤ cutL p.CQ x.n x.s := by
    have hh := (List.mem_filter.mp (List.mem_filter.mp hz).1).1
    obtain ⟨a,b⟩ := z
    have hp := (P22.demand_probe L₀ p x w hw r hr hh).1
    have hu := B2.RowsCX.global_width hd Q ε h hx a hp
    have hm := longBits_le L₀ p x a
    change 57344 * longBits L₀ p x a ≤ _
    omega
  have hb : 57344 * largeCost w r ≤ 5120 * cutL p.CQ x.n x.s := by
    rw [largeCost,← List.sum_map_mul_left]
    exact (B1.CX.sum_bound _ _ _ he).trans (Nat.mul_le_mul_right _ hc)
  omega

theorem long_of_large {r : D11.Record L₀ p x} (hx : OK (L₀).K ε p x)
    (hw : x.P.live w) (hr : r ∈ D11.records L₀ p x w) (hk : Retained L₀ p x r)
    (hb : 11 * largeCost w r ≤ cutL p.CQ x.n x.s) :
    10 * longCost w r ≤ cutL p.CQ x.n x.s := by
  let s : altKimi.Source L₀ p x := ⟨w,hw,r,hr⟩
  have hwin : 4096 * (windowCost w r + B1.CX.allocation B2.RowsCX.rankRate s) ≤ price r :=
    B2.RowsCX.windows_paid hd Q ε h hx.1 s
  have hp : price r ≤ cutL p.CQ x.n x.s :=
    (Nat.mul_le_mul_left (L₀).charge hk).trans (fits_depth hd Q ε h p x hx)
  have he : (L₀).charge * (exceptions w r).length ≤ 3 * price r := by
    refine (Nat.mul_le_mul_left _ (exceptions_grade hd Q ε h hx.1 hr)).trans ?_
    rw [Nat.mul_left_comm,price]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have hu := remove_small w r
  omega

end AtPlan

def LargeRanks := Needed (fun {_} {_} {p} {x} w r =>
  1706 < D8.zGrade r.parts → 5120 < (large w r).length →
  11 * largeCost w r ≤ cutL p.CQ x.n x.s)

theorem dense_of_large (h : LargeRanks) : DenseRanks := by
  intro d m hd Q ε hε p x hx w hw ρ u r hr hk hn hg _
  apply long_of_large hd Q ε hε hx hw hr hk
  rcases le_or_gt (large w r).length 5120 with hs|hs
  · exact large_cost_of_count hd Q ε hε hx hw hr hs
  exact h hd Q ε hε p x hx w hw ρ u r hr hk hn hg hs

end LargeGroups

end CritFPTAS.CA1V2J.P22.K.A2.CX

namespace CritFPTAS.CA1V2J.P22.K.A2
open CX
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- Certificates for any admissible code, independently of the volume estimate. -/
theorem certified_cx : S1.Certified :=
  certified_of_trigger (trigger_of_residuals markedForecast_proof
    (static_of_scalar scalar_landing_proof))

/-- Assembly at the public cutoff. A linear volume estimate is one way
to discharge the premise, via CX.codeFits_of_volume. -/
theorem a2_1_proof_cx (hfits : S1.CodeFits) : A2_1 :=
  S1.a2_1_of_pieces hfits certified_cx

/-- The budget is the only remaining obligation. -/
theorem a2_1_iff_codeFits_cx : A2_1 ↔ S1.CodeFits :=
  ⟨fun h => (S1.pieces_of_a2_1 h).1, a2_1_proof_cx⟩

/-- A purely quantitative sufficient condition without a code premise. -/
theorem a2_1_of_bounds_cx {A : RankAllowance} (hc : CoverBound A) (hr : RankBound A) :
    A2_1 :=
  a2_1_proof_cx (fits_of_bounds hc hr)

/-- It suffices to cover each footprint locally within the cost bound.
The overlap test connects the local covers. -/
theorem a2_1_of_local_bounds_cx {A : RankAllowance} (hc : LocalBound A) (hr : RankBound A) :
    A2_1 :=
  a2_1_of_bounds_cx (coverBound_of_local hc) hr

open AH AH.N ReadoutAsm CA2 SC.Phi

/-- A retained component consisting entirely of correction signs is issued
without any cover, payload or rank assumption. -/
theorem correction_issued_cx {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ)
    (h : 0 < ε) (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
    (w : Word d x.t) (hw : x.P.live w) (ρ : Fin x.t → Fin m)
    (u : Trace.Base (plan hd Q ε h) p x) (r : D11.Record (plan hd Q ε h) p x)
    (hr : r ∈ D11.records (plan hd Q ε h) p x w) (hk : Retained (plan hd Q ε h) p x r)
    (hn : AH.setE1 (piece Q (plan hd Q ε h) p x w ρ r.parts u.fixed) ≠ 0)
    (he : r.parts = []) : Issued (plan hd Q ε h) p x w u r := by
  obtain ⟨s,hc,hl⟩ := fits_correction hd Q ε h hx hw hr hk he
  obtain ⟨c,hC⟩ := certified_cx hd Q ε h p x hx w hw ρ u r hr hk hn s hc hl
  have hg : 1 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  exact S1.issued_of hd hg hw hr hc hl hC

/-- The two estimates on participating parts and the aggregate rank bound
for records with many expensive demands give the full frozen statement. -/
theorem a2_1_of_parts_cx (hc : CoverParts) (hf : FieldsParts) (hl : DenseRanks) : A2_1 :=
  a2_1_proof_cx (fits_of_parts hc hf hl)

theorem selfFactor_of_parts_cx (hc : CoverParts) (hf : FieldsParts) (hl : DenseRanks)
    (h₂ : A2_2) : PieceA2 :=
  selfFactor_of_pieces (a2_1_of_parts_cx hc hf hl) h₂

/-- The positive witnesses can be attached after covering the support,
tags, window sites and centers. -/
def CoverSitesCX := Needed (fun w r => r.parts ≠ [] → Witness.Reduced w r)

theorem coverParts_of_sites_cx (hc : CoverSitesCX) : CoverParts := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn he
  exact Witness.cover hd Q ε h hx.1 hr (hc hd Q ε h p x hx w hw ρ u r hr hk hn he)

theorem fieldsParts_cx : FieldsParts := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn he
  exact B1.CX.Fields.partData_paid hd Q ε h hx.1 r hr

theorem a2_1_of_estimates_cx (hc : CoverSitesCX) (hl : DenseRanks) : A2_1 :=
  a2_1_of_parts_cx (coverParts_of_sites_cx hc) fieldsParts_cx hl

theorem selfFactor_of_estimates_cx (hc : CoverSitesCX) (hl : DenseRanks)
    (h₂ : A2_2) : PieceA2 :=
  selfFactor_of_pieces (a2_1_of_estimates_cx hc hl) h₂

/-! ## Sharing the estimates with the schedule proof

Use the supporting sets in the B1 estimate before assuming that any
code exists. At this stage a comparison of the total length with the
price ordering loses at most one twenty-fifth of the record price. -/
open private B1.CX.name_cost from CritFPTAS.CA1V2_P22K_B1_cx
open private B1.CX.walk_le from CritFPTAS.CA1V2_P22K_B1_cx_Tour

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def SupportCX := Needed (fun w r => r.parts ≠ [] → B1.CX.Branches.Skeleton w r)

def PriceComparisonCX := Needed (fun {_} {L} {p} {x} w r =>
  r.parts ≠ [] → B1.CX.bits w r ≤
    ((D11.demands L p x w r).map fun z =>
      (B1.CX.ByPrice.spelling L p x z.1).length).sum + CX.price r / 25)

/-- The comparison includes the case of price-ordered spellings.
It also allows exchanges between demands of the same record. -/
theorem priceComparison_of_order_cx
    (h : Needed (fun {_} {L} {p} {x} w r => r.parts ≠ [] →
      ∀ z ∈ D11.demands L p x w r,
        (D11.spelling L p x z.1).length ≤ (B1.CX.ByPrice.spelling L p x z.1).length)) :
    PriceComparisonCX := by
  intro d m hd Q ε hε p x hx w hw ρ u r hr hk hn he
  apply le_trans _ (Nat.le_add_right _ _)
  unfold B1.CX.bits
  exact List.sum_le_sum (h hd Q ε hε p x hx w hw ρ u r hr hk hn he)

private theorem volume_of_shared_cx {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ)
    (h : 0 < ε) {p : Par} {x : Instc d} (hR : 1 ≤ p.R)
    (s : altKimi.Source (plan hd Q ε h) p x)
    (hs : B1.CX.Branches.Skeleton s.v s.recd)
    (hb : 24 * B1.CX.bits s.v s.recd ≤ CX.price s.recd) :
    Volume s.v s.recd := by
  have hp := B1.CX.Branches.parts_of_skeleton hd Q ε h hR s hs
  obtain ⟨C,hC,hsub,hc⟩ := B1.CX.cover_of_parts hd Q ε h hR s hp
  let n := 4 * (C.card - 1)
  refine ⟨C,B1.CX.detailCost s.recd n,hC,hsub,B1.CX.details_le s.v s.recd,?_⟩
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr hC.1
  have hf := B1.CX.Fields.record_fields hd Q ε h hR s
  have hw := B1.CX.walk_le s C.card hpos
  have hwin : 4096 * (B1.CX.windowCost s.v s.recd + B1.CX.allocation B1.CX.rate s) ≤
      CX.price s.recd := B2.RowsCX.windows_paid hd Q ε h hR s
  have hbudget : 4096 * s.charge ≤ CX.price s.recd :=
    Nat.mul_le_mul_right _ (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (B2.RowsCX.contour_price hd Q ε h))
  rw [B1.CX.name_cost]
  dsimp only [B1.CX.walkCost,n] at hw ⊢
  omega

theorem a2_1_of_shared_cx (hs : SupportCX) (hp : PriceComparisonCX) : A2_1 := by
  apply a2_1_proof_cx
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
  by_cases he : r.parts = []
  · exact fits_correction hd Q ε h hx hw hr hk he
  have hb := hp hd Q ε h p x hx w hw ρ u r hr hk hn he
  let s : altKimi.Source (plan hd Q ε h) p x := ⟨w,hw,r,hr⟩
  have hh : 4096 * ((D11.demands (plan hd Q ε h) p x w r).map fun z =>
      (B1.CX.ByPrice.spelling (plan hd Q ε h) p x z.1).length).sum ≤ CX.price r :=
    B1.CX.revised_paid hd Q ε h hx.1 s
  have hb' : 24 * B1.CX.bits w r ≤ CX.price r := by omega
  have hv := volume_of_shared_cx hd Q ε h hx.1 s
    (hs hd Q ε h p x hx w hw ρ u r hr hk hn he) hb'
  have hg : 1 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  exact code hg hw hr hv ((Nat.mul_le_mul_left (plan hd Q ε h).charge hk).trans
    (fits_depth hd Q ε h p x hx))

theorem a2_1_of_large_cx (hc : CoverSitesCX) (hl : LargeRanks) : A2_1 :=
  a2_1_of_estimates_cx hc (dense_of_large hl)

theorem selfFactor_of_large_cx (hc : CoverSitesCX) (hl : LargeRanks)
    (h₂ : A2_2) : PieceA2 :=
  selfFactor_of_pieces (a2_1_of_large_cx hc hl) h₂

section Support

open Finset B1.CX.Branches B2.RowsCX SCLevelsN1518
open private B1.CX.Branches.attach from CritFPTAS.CA1V2_P22K_B1_cx_Assembly
open private B1.CX.Branches.row_bound from CritFPTAS.CA1V2_P22K_B1_cx_Branches

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  {p : Par} {x : Instc d} {w : Word d x.t} {I : Part d x.t}
local notation "L₀" => (plan hd Q ε h)
local notation "A" => (D0.margin hd ε + 1)
local notation "P" => (D0.lengthPrice hd ε + 1)
local notation "D" => ((d+2)^2)

/-- The branch construction also fits the smaller allowance needed to
spend seven eighths of the public cutoff on probe descriptions. -/
private theorem branches_paid_cx (hR : 1 ≤ p.R) {r : D11.Record L₀ p x}
    (hr : r ∈ D11.records L₀ p x w) (hi : I ∈ r.parts) :
    4096 * fee L₀ x I ≤ (L₀).charge * I.cost := by
  obtain ⟨_,_,_,_,hs,hg,hu⟩ := small_parameters hd Q ε h
  obtain ⟨he,hc,hspan⟩ := part_bounds hd Q ε h hR hr hi
  have hb : (D11.raw L₀ x I).card * ((2*((L₀).block.g+9)+1)*D) ≤
      15 * D * A * P * I.cost := by
    calc
      _ ≤ A * I.cost * ((15*P)*D) := Nat.mul_le_mul (hc.trans (Nat.mul_le_mul_right _ hs))
        (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  have hrw : ((D4.rows I.recd).map (rowFee L₀ I.recd)).sum ≤
      256 * D * A * P * I.cost := by
    calc
      _ ≤ 256 * A * ((D4.rows I.recd).map (units I.recd)).sum := by
        rw [← List.sum_map_mul_left]
        exact List.sum_le_sum fun q hq => B1.CX.Branches.row_bound hd Q ε h ((fee_part hr hi).2 q hq)
      _ ≤ 256 * A * (P * I.cost) :=
        Nat.mul_le_mul_left _ ((units_le hr hi he hspan).trans (Nat.mul_le_mul_right _ hu))
      _ = 256 * 1 * A * P * I.cost := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity)))))
  refine le_trans ?_ (Nat.mul_le_mul_right I.cost (contour_price hd Q ε h))
  unfold fee
  simp only [Nat.mul_assoc] at hb hrw ⊢
  omega

def LocalSupportCX := Needed (fun {_} {L} {_} {x} w r => r.parts ≠ [] →
  ∃ C : Finset x.V, 4096 * C.card ≤ L.charge * D8.zGrade r.parts ∧
    ∀ I ∈ r.parts, ∃ B ⊆ C, isConn x.P.GS B ∧ Supports L x w I B)

theorem coverParts_of_support_cx (hc : LocalSupportCX) : CoverParts := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn he
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨C,hc,hb⟩ := hc hd Q ε h p x hx w hw ρ u r hr hk hn he
  obtain ⟨U,hu,hcov⟩ := B1.CX.Branches.attach hx.1 hg hw hr hb r.parts (List.Subset.refl _)
  have hh : 4096 * (r.parts.map (fee L x)).sum ≤ L.charge * D8.zGrade r.parts := by
    rw [D8.zGrade,← List.sum_map_mul_left,← List.sum_map_mul_left]
    exact List.sum_le_sum fun I hi => branches_paid_cx hd Q ε h hx.1 hr hi
  refine ⟨_,hcov,?_⟩
  have := card_union_le C U
  change 2048 * (C ∪ U).card ≤ L.charge * D8.zGrade r.parts
  change 4096 * C.card ≤ L.charge * D8.zGrade r.parts at hc
  change U.card ≤ (r.parts.map (fee L x)).sum at hu
  omega

theorem a2_1_of_support_cx (hc : LocalSupportCX) (hl : LargeRanks) : A2_1 :=
  a2_1_of_parts_cx (coverParts_of_support_cx hc) fieldsParts_cx (dense_of_large hl)

end Support

section Exceptional

open Finset
open B1.CX (walkCost)
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

/-- The traversal exists independently of the binary descriptor ranks.
This statement gives no upper bound on the size of its final header. -/
theorem hasCode_cx {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
    {w : Word d x.t} {r : D11.Record L p x}
    (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hr : r ∈ D11.records L p x w)
    (hwalk : WalkPaid w r) (hprice : CX.price r ≤ cutL p.CQ x.n x.s) :
    ∃ s, D11.recordCode L p x w r = some s := by
  classical
  obtain ⟨C,hcov,hpay⟩ := hwalk
  let z := D6.vertex x w (D11.issuer x w (need w r))
  have hu : z ∈ need w r :=
    (Contour.issuer_mem x w hw _ (Contour.required_sub p x L w _ _)
      (Contour.record_nonempty p x L w (by omega) hw r hr)).2
  have hm := Dictionary.required_marks L p x w r hu
  obtain ⟨S,hsc,hs,hmark⟩ := CX.glue (Contour.record_data p x L w r hr).2.2 hcov hm
  have hsub : CX.route w r ⊆ S := by rw [route_eq_marks hR hg hw hr]; exact hmark
  have hle : 4 * (S.card - 1) ≤ cutL p.CQ x.n x.s := by
    have := card_le_card hsc
    dsimp only [walkCost] at hpay
    omega
  obtain ⟨b,hwalk,_⟩ := CX.tour z _ _ hs (hmark hm) hsub hle
  change ∃ s, D11.frame p x z (need w r) (D11.marks L p x w r)
    (Dictionary.namesOf L p x w r) (Dictionary.tailOf L p x w r)
    (D11.details x w r.parts) = some s
  unfold D11.frame
  unfold CX.route at hwalk
  simp only [hwalk]
  exact ⟨_,rfl⟩

/-- The remaining check only concerns costs. It is restricted to records
where all three quantitative tests fail simultaneously. -/
def ExceptionalLengthsCX := Needed (fun {_} {L} {p} {x} w r =>
  1706 < D8.zGrade r.parts → 5120 < (large w r).length →
  cutL p.CQ x.n x.s < 11 * largeCost w r →
  ∀ s, D11.recordCode L p x w r = some s → s.length ≤ cutL p.CQ x.n x.s)

theorem exceptionalLengths_of_a2_1_cx (ha : A2_1) : ExceptionalLengthsCX := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn _ _ _ s hs
  obtain ⟨t,ht,hl⟩ := (a2_1_iff_codeFits_cx.mp ha) hd Q ε h p x hx w hw ρ u r hr hk hn
  rwa [← Option.some.inj (ht.symm.trans hs)]

theorem codeFits_of_exceptional_cx (hc : WalkBound) (he : ExceptionalLengthsCX) :
    S1.CodeFits := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
  have hwk := hc hd Q ε h p x hx w hw ρ u r hr hk hn
  rcases le_or_gt (D8.zGrade r.parts) 1706 with hg|hg
  · exact fits_low_grade hd Q ε h hx hw hr hk hwk hg
  rcases le_or_gt (11 * largeCost w r) (cutL p.CQ x.n x.s) with hb|hb
  · exact fits_of_long hd Q ε h hx hw hr hk hwk (long_of_large hd Q ε h hx hw hr hk hb)
  have hm : 5120 < (large w r).length := lt_of_not_ge fun hm =>
    hb.not_ge (large_cost_of_count hd Q ε h hx hw hr hm)
  have hblock : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨s,hs⟩ := hasCode_cx hx.1 hblock hw hr hwk
    ((Nat.mul_le_mul_left (plan hd Q ε h).charge hk).trans (fits_depth hd Q ε h p x hx))
  exact ⟨s,hs,he hd Q ε h p x hx w hw ρ u r hr hk hn hg hm hb s hs⟩

theorem a2_1_iff_exceptional_of_support_cx (hc : LocalSupportCX) :
    A2_1 ↔ ExceptionalLengthsCX :=
  ⟨exceptionalLengths_of_a2_1_cx, fun he => a2_1_proof_cx (codeFits_of_exceptional_cx
    (walkBound_of_parts (coverParts_of_support_cx hc) fieldsParts_cx) he)⟩

end Exceptional

section Prices

/-- This estimate can be proved before running the record encoder.
B1 uses the same inequality on the subset of records already encoded. -/
def PrepriceCX (sp : ∀ {d : ℕ}, Plan d → Par → (x : Instc d) →
    D11.Probe x.V → D5.Bits) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
    ∀ s : altKimi.Source (plan hd Q ε h) p x, s.charge ≤ H p x →
      4096 * ((D11.demands (plan hd Q ε h) p x s.v s.recd).map fun z =>
        (sp (plan hd Q ε h) p x z.1).length).sum ≤ CX.price s.recd

theorem preprice_byPrice_cx : PrepriceCX B1.CX.ByPrice.spelling := by
  intro d m hd Q ε h p x hx s _
  exact B1.CX.revised_paid hd Q ε h hx.1 s

theorem preprice_of_prefixes_cx
    (hp : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
      ∀ s : altKimi.Source (plan hd Q ε h) p x, s.charge ≤ H p x →
        B1.CX.LongPrefixes s.v s.recd) : PrepriceCX D11.spelling := by
  intro d m hd Q ε h p x hx s hs
  exact B1.CX.frozen_paid hd Q ε h hx.1 s (hp hd Q ε h p x hx s hs)

theorem a2_1_of_preprice_cx (hwk : WalkBound) (hp : PrepriceCX D11.spelling) : A2_1 := by
  apply a2_1_proof_cx
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
  have hcost : 4096 * B1.CX.bits w r ≤ CX.price r :=
    hp hd Q ε h p x hx ⟨w,hw,r,hr⟩ hk
  have hprice : CX.price r ≤ cutL p.CQ x.n x.s :=
    (Nat.mul_le_mul_left (plan hd Q ε h).charge hk).trans (fits_depth hd Q ε h p x hx)
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact fits_of_public hx.1 hg hw hr (hwk hd Q ε h p x hx w hw ρ u r hr hk hn) hprice (by omega)

end Prices

section Size
open Finset
variable {d m : ℕ} {p : Par} {x : Instc d} {w : Word d x.t}

theorem large_card_cx {L : Plan d} {r : D11.Record L p x} {z : D11.Probe x.V × Bool}
    (hz : z ∈ large w r) :
    L.charge < 8192 * ((x.P.gsBall z.1.radius z.1.center).card + 1) ∧
    2 ^ (L.charge / 8192) ≤ (longSets L p x z.1).card := by
  have he := of_decide_eq_true (List.mem_filter.mp hz).2
  let a := z.1
  let k := (x.P.gsBall a.radius a.center).card
  have hrank : (longSets L p x a).card ≤ 2 ^ k := by
    apply (long_le_rank L p x a).trans
    refine (D11.testRank_le_card L p x _ a).trans ?_
    exact altKimi.probeGroup_card_le (L := L) (p := p) (x := x) a
  have hbits : longBits L p x a ≤ k + 1 :=
    (Nat.digits_length_le_iff (by decide) _).mpr (lt_of_le_of_lt hrank
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  refine ⟨lt_of_lt_of_le he (Nat.mul_le_mul_left _ hbits),?_⟩
  apply le_of_not_gt
  intro hlt
  have hsmall : longBits L p x z.1 ≤ L.charge / 8192 :=
    (Nat.digits_length_le_iff (by decide) _).mpr hlt
  omega

/-- A sufficient size test that does not require any assumption on
the enumeration of each filtered dictionary. -/
theorem small_instance_cx (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (hx : OK (plan hd Q ε h).K ε p x)
    (hs : 8192 * (x.n + 1) ≤ (plan hd Q ε h).charge)
    {r : D11.Record (plan hd Q ε h) p x} (hw : x.P.live w)
    (hr : r ∈ D11.records (plan hd Q ε h) p x w) (hk : Retained (plan hd Q ε h) p x r)
    (hwalk : WalkPaid w r) : Fits w r := by
  have hu : Fintype.card x.V ≤ x.n := hx.2.2.2.2.2.2.2.2.2.2.1
  have hem : large w r = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    exact (large_card_cx hz).1.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_succ
      ((Finset.card_le_univ (x.P.gsBall z.1.radius z.1.center)).trans hu))).trans hs)
  exact fits_of_long hd Q ε h hx hw hr hk hwalk (long_of_large hd Q ε h hx hw hr hk
    (large_cost_of_count hd Q ε h hx hw hr (by simp [hem])))

end Size

section Closure
open Finset B1.CX.Branches SCLevelsN1518
open private B1.CX.Branches.sup_bound from CritFPTAS.CA1V2_P22K_B1_cx_Cloud
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

private theorem scale_cloud_cx (n d a p u : ℕ) (hu : u ≤ 8 * p * n) :
    4096 * (u * a) ≤ 4096 * (8192 * (d+2)^2 * a * p) * n := by
  have hd' : 1 ≤ (d+2)^2 := Nat.succ_le_of_lt (by positivity)
  calc
    _ ≤ 4096 * (8 * p * n * a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu)
    _ = 4096 * (8 * a * p) * n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by omega))))

theorem localSupport_cx : LocalSupportCX := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn _
  let L := plan hd Q ε h
  let P := D0.lengthPrice hd ε + 1
  let A := D0.margin hd ε + 1
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  refine ⟨cloud w r,?_,?_⟩
  · let us := r.parts.flatMap fun I => (D11.support L x w I).toList
    have hu : us.toFinset.card ≤ 8 * P * D8.zGrade r.parts := by
      refine (List.toFinset_card_le _).trans ?_
      rw [D8.zGrade,← List.sum_map_mul_left]
      dsimp only [us]
      rw [List.length_flatMap]
      apply List.sum_le_sum
      intro I hi
      change (D11.support L x w I).toList.length ≤ 8 * P * I.cost
      rw [Finset.length_toList]
      have hb := B2.RowsCX.part_bounds hd Q ε h hx.1 hr hi
      exact B1.CX.Branches.sup_bound L.site (D0.lengthPrice hd ε) I.cost _ _
        (support_count hr hi hb.1) hb.2.1 (B2.RowsCX.small_parameters hd Q ε h).2.2.2.2.2.2
    have hv : (cloud w r).card ≤ us.toFinset.card * A :=
      card_biUnion_le_card_mul us.toFinset (fun z => x.P.gsBall (L.block.Dc + 2) z) A fun z _ =>
        (x.P.gsBall_card_le _ _).trans (ball_price hd Q ε h)
    exact (Nat.mul_le_mul_left 4096 hv).trans ((scale_cloud_cx _ d A P _ hu).trans
      (Nat.mul_le_mul_right _ (B2.RowsCX.contour_price hd Q ε h)))
  · intro I hi
    let b : B1.CX.Branches.Issuer w r I := ⟨hx.1,hg,hw,hr,hi⟩
    exact ⟨zone w r I,compOf_subset _ _ _,b.connected,b.supports b.landings b.declared⟩

theorem coverParts_cx : CoverParts :=
  coverParts_of_support_cx localSupport_cx

theorem walkBound_cx : WalkBound :=
  walkBound_of_parts coverParts_cx fieldsParts_cx

theorem a2_1_of_ranks_cx (hl : LargeRanks) : A2_1 :=
  a2_1_of_support_cx localSupport_cx hl

theorem selfFactor_of_ranks_cx (hl : LargeRanks) (h₂ : A2_2) : PieceA2 :=
  selfFactor_of_pieces (a2_1_of_ranks_cx hl) h₂

end Closure

theorem a2_1_iff_exceptional_cx : A2_1 ↔ ExceptionalLengthsCX :=
  a2_1_iff_exceptional_of_support_cx localSupport_cx

theorem a2_1_and_B1_cx (hp : PrepriceCX D11.spelling) : A2_1 ∧ B2.PieceB1 := by
  refine ⟨a2_1_of_preprice_cx walkBound_cx hp,B1.CX.pieceB1_of_priced ?_⟩
  intro d m hd Q ε h p x hx s _ hs
  exact hp hd Q ε h p x hx s hs

theorem a2_1_of_comparison_cx (hp : PriceComparisonCX) : A2_1 := by
  refine a2_1_of_shared_cx ?_ hp
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn he
  obtain ⟨C,hc,hs⟩ := localSupport_cx hd Q ε h p x hx w hw ρ u r hr hk hn he
  exact ⟨C,by omega,hs⟩

/-- The exact remaining expense consists of descriptor bits and their
two unary length fields, measured at the issuing vertex. -/
theorem a2_1_iff_budget_cx : A2_1 ↔ Spell.Budget D11.spelling := by
  refine a2_1_iff_codeFits_cx.trans ?_
  change Spell.Sized D11.spelling ↔ _
  exact ⟨Spell.budget_of_sized, Spell.sized_of_budget walkBound_cx⟩

theorem selfFactor_of_budget_cx (hp : Spell.Budget D11.spelling) (h₂ : A2_2) :
    PieceA2 :=
  selfFactor_of_pieces (a2_1_iff_budget_cx.mpr hp) h₂

/-- Erasing only the descriptor payload leaves at least seven eighths
of the public cutoff for the descriptor bits and their length fields. -/
theorem stripped_cx : Needed (fun {_} {_} {p} {x} w r =>
    ∃ e, Spell.encode w r (fun _ => []) = some e ∧
      8 * e.length ≤ cutL p.CQ x.n x.s) := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hp : CX.price r ≤ cutL p.CQ x.n x.s :=
    (Nat.mul_le_mul_left L.charge hk).trans (fits_depth hd Q ε h p x hx)
  obtain ⟨e,he,hl⟩ := Spell.erasure hx.1 hg hw hr
    (walkBound_cx hd Q ε h p x hx w hw ρ u r hr hk hn) hp
  exact ⟨e,he,hl.trans hp⟩

/-- In particular the frozen encoder always returns a code. -/
theorem encoded_cx : Needed (fun {_} {L} {p} {x} w r =>
    ∃ s, D11.recordCode L p x w r = some s) := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact hasCode_cx hx.1 hg hw hr (walkBound_cx hd Q ε h p x hx w hw ρ u r hr hk hn)
    ((Nat.mul_le_mul_left L.charge hk).trans (fits_depth hd Q ε h p x hx))

/-- The staged price order fits on the very same records and walks. -/
theorem byPrice_fits_cx : Spell.Sized B1.CX.ByPrice.spelling :=
  Spell.sized_of_budget walkBound_cx (Spell.budget_byPrice walkBound_cx)

/-- Every retained nonzero record passes the physical hit test, even
before imposing the public bound on the length of the label. -/
theorem frozen_hits_cx :
    ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
      OK (plan hd Q ε h).K ε p x →
      ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
        (r : D11.Record (plan hd Q ε h) p x),
        r ∈ D11.records (plan hd Q ε h) p x w → Retained (plan hd Q ε h) p x r →
        AH.setE1 (piece Q (plan hd Q ε h) p x w ρ r.parts u.fixed) ≠ 0 →
        ∃ s, D11.recordCode (plan hd Q ε h) p x w r = some s ∧ Spell.Valid w u r s := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
  obtain ⟨s,hs⟩ := encoded_cx hd Q ε h p x hx w hw ρ u r hr hk hn
  have ht := Spell.ticket hd Q ε h walkBound_cx
    (trigger_of_residuals markedForecast_proof (static_of_scalar scalar_landing_proof))
    hx hw ρ u r hr hk hn
  exact ⟨s,hs,Spell.valid (f := D11.spelling (plan hd Q ε h) p x)
    hd (S1.plan_g hd Q ε h) hw hr hs ht⟩

theorem complete_iff_budget_cx (sp : Spell.Rule) : Spell.Complete sp ↔ Spell.Budget sp :=
  Spell.complete_iff walkBound_cx
    (trigger_of_residuals markedForecast_proof (static_of_scalar scalar_landing_proof)) sp

/-- The exact residual after paying every digit needed by the whole
equal-or-cheaper group, regardless of the order of tied prices. -/
theorem a2_1_iff_suffix_cx : A2_1 ↔ Spell.SuffixFits D11.spelling :=
  a2_1_iff_budget_cx.trans (Spell.budget_iff_suffix walkBound_cx _)

theorem a2_1_of_inversions_cx (hi : Needed (fun {_} {_} {p} {x} w r =>
    4096 * Spell.inversionBits w r ≤ 447 * cutL p.CQ x.n x.s)) : A2_1 :=
  a2_1_iff_budget_cx.mpr (Spell.budget_of_inversions walkBound_cx hi)

/-- With the staged price order, all three components of issuance
(size, syntax, and every record trial) hold without a premise. -/
theorem a2_1_byPrice_cx : Spell.Complete B1.CX.ByPrice.spelling :=
  (complete_iff_budget_cx _).mpr (Spell.budget_byPrice walkBound_cx)

/-- Changing only the spelling in the report encoder suffices. This
uses the original free table and both independent multiplicity proofs. -/
theorem pieceA2_byPrice_cx : Spell.Replay.Piece B1.CX.ByPrice.spelling :=
  Spell.Replay.of_complete a2_1_byPrice_cx

/-- The specialization needs only the spelling identity. The frozen
and staged orders do not have this identity by definition in revision 6. -/
theorem a2_1_of_level_order_cx (he : @D11.spelling = @B1.CX.ByPrice.spelling) : A2_1 := by
  apply Spell.complete_frozen.mp
  rw [he]
  exact a2_1_byPrice_cx

theorem pieceA2_of_level_order_cx (he : @D11.spelling = @B1.CX.ByPrice.spelling) : PieceA2 :=
  selfFactor_of_pieces (a2_1_of_level_order_cx he) Spell.Replay.free_proof

/-- The comparison here is on the actual port cost. It allows savings
on one descriptor to pay for additional bits of another. -/
theorem a2_1_of_total_cx (hc : Needed (fun {_} {L} {p} {x} w r =>
    Spell.total w r (D11.spelling L p x) ≤
      Spell.total w r (B1.CX.ByPrice.spelling L p x))) : A2_1 := by
  apply a2_1_iff_budget_cx.mpr
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn e he
  exact (Nat.add_le_add_left (hc hd Q ε h p x hx w hw ρ u r hr hk hn) e.length).trans
    (Spell.budget_byPrice walkBound_cx hd Q ε h p x hx w hw ρ u r hr hk hn e he)

/-- Issue every retained nonzero record using the price order (packets.md:37,44,94–104). -/
theorem a2_1_proof : A2_1 := a2_1_of_level_order_cx rfl

/-- The self-factor identity at the selected plan (packets.md:46,83–88,123). -/
theorem pieceA2_proof : PieceA2 := selfFactor_of_pieces a2_1_proof Spell.Replay.free_proof

end CritFPTAS.CA1V2J.P22.K.A2
end
