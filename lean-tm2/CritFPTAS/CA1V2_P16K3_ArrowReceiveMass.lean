import CritFPTAS.CA1V2_P16K3_ArrowColumn
import CritFPTAS.CA1V2_P16K3_ArrowLabel
import CritFPTAS.CA1V2_P16K3_ArrowSourceInj
import CritFPTAS.CA1V2_P16K3_TermScreen
import CritFPTAS.CA1V2_P25_Supply

/-! # Paying for scalar receivers

The stretch interval of a record lies in its time support. Its remaining
keys are covered by the two terminal legs and the output tag. These bounds
also hold for records coming from the empty-obstacle archive.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX P7K P7K.S2w P21
open scoped Classical
open private P25.Volume.Fits P25.Volume.stretch_fit P25.Volume.Fits.card
  from CritFPTAS.CA1V2_P25_Volume
open private P25.Volume.LeanRow P25.Volume.slot_legs from CritFPTAS.CA1V2_P25_Supply
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d t m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {z : CanonPart d x.t} {q : D4.Inc d}

theorem Context.str_sites (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : Context L p x w c) (ho : isOpt L p x c) (hs : ∀ I ∈ c, EmptySource L p x I)
    (hz : z ∈ records L p c) {i : ℕ} (hi : z.core.recd.base.strPiv.head? = some i) :
    (node z).1 + 1 - i ≤ (sites L z).card := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  change I.recd.base.strPiv.head? = some i at hi
  change I.recd.base.tmark + 1 - i ≤ (Fibre.sites L I).card
  obtain ⟨B,idx,hidx⟩ := hs I hI
  obtain ⟨v,ht,hcd,hterm,hstr,hpiv⟩ := hc.profile_data ho hI
  rw [hidx,S3w.restrict_terminal] at ht
  rw [hidx,S3w.restrict_stretch] at hstr hpiv
  let a := Path.replayAt L p x ∅ idx.val
  have ha : a ∈ finals L p x ∅ := Slice.final_mem idx.property.1
  obtain ⟨hw,hs,-⟩ := P23.single_free hd L p x hr hg ha idx.property.2 ht
  have hin := (P23.sentinel_valid L p x (n := rounds L p x ∅) hr hg ha).1
  have hj : I.recd.base.tmark < x.t :=
    (empty_single_cd_pivots hd L p x hr hg idx.property.1 idx.property.2 ht hcd).2.1
  have hu : I.recd.base.tmark ≤ I.recd.base.last := by
    have hv := (hin.pos v (hw.symm ▸ (by simp : v ∈ B.stretch ++ [v]))).2
    unfold WWord.StPos at hv
    rw [hcd] at hv
    rw [IRec.last,hterm]
    exact hv.2
  have hl : I.recd.base.first ≤ i := by
    rw [IRec.first,hstr]
    rw [hpiv] at hi
    cases hB : B.stretch with
    | nil => simp [hB] at hi
    | cons u us =>
      have hm : u ∈ B.stretch := by rw [hB]; simp
      have hp := (hin.pos u (hw.symm ▸ List.mem_append_left [v] hm)).2
      have hsome := hs u hm
      rw [hB,List.map_cons,List.head?_cons] at hi
      rw [← Option.some.inj hi]
      change u.s ≤ u.st.cdPiv.getD 0
      unfold WWord.StPos at hp
      cases he : u.st <;> simp [he,WSt.cdPiv] at hsome hp ⊢
      exact hp.1
  have hsub : Icc i I.recd.base.tmark ⊆ (Fibre.sites L I).image Fin.val := by
    intro n hn
    obtain ⟨hm,hM⟩ := mem_Icc.mp hn
    have hnt := hM.trans hj.le
    have hpad : n ∈ I.recd.base.pad L.block.toV1 :=
      mem_pad_of_Icc (by omega : 1 ≤ L.block.g) (hl.trans hm) (hM.trans hu)
    exact mem_image.mpr ⟨⟨n,Nat.lt_succ_of_le hnt⟩,
      sites_mem_of_supp hnt (mem_union_left _ (mem_union_left _ hpad)),rfl⟩
  exact (Nat.card_Icc ..).symm.le.trans ((card_le_card hsub).trans card_image_le)

theorem Context.wire_volume (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hD : 1 ≤ L.block.Dc) (hc : Context L p x w c) (ho : isOpt L p x c)
    (hs : ∀ I ∈ c, EmptySource L p x I) (hz : z ∈ records L p c)
    (hq : Terminal z.core.recd q) :
    ReqScalar.volume x (wireDecls L x w (node z).1 z.core.recd.base.strPiv.head? (unw q)) ≤
      4 * (P25.Volume.cap d L.block.Dc : ℝ) *
        (((sites L z).card : ℝ) + (P16K3.Terminal.size q.1 : ℝ) + 1) := by
  let C := P25.Volume.cap d L.block.Dc
  have hlast : (P25.Volume.keys (D4.rowFaces L x w (unw q))).card ≤
      (4 + 2 * P16K3.Terminal.size q.1) * C := by
    refine (P25.Volume.row_bound L x w hd hD _).trans (Nat.mul_le_mul_right _ ?_)
    obtain ⟨h1,h2⟩ := P25.Volume.slot_legs L x w _ _ _ _ _ (hc.unw_atSlot ho hz hq)
    unfold P25.Volume.rowUnits
    have ht : (unw q).1.traj ≤ P16K3.Terminal.size q.1 := Nat.le_add_right _ _
    omega
  have hmain : ReqScalar.volume x (wireDecls L x w (node z).1
      z.core.recd.base.strPiv.head? (unw q)) ≤
      ((2 * (sites L z).card + (4 + 2 * P16K3.Terminal.size q.1)) * C : ℕ) := by
    unfold ReqScalar.volume wireDecls
    cases hi : z.core.recd.base.strPiv.head? with
    | none =>
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      apply Nat.cast_le.mpr
      exact hlast.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    | some i =>
      have ht := hc.str_sites hd hr hg ho hs hz hi
      have h1 := P25.Volume.Fits.card (P25.Volume.stretch_fit hd L x w
        (some ((node z).1 * (d+5))) i (node z).1)
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      rw [← Nat.cast_add]
      apply Nat.cast_le.mpr
      rw [add_mul]
      exact Nat.add_le_add (h1.trans (Nat.mul_le_mul_right C (Nat.mul_le_mul_left 2 ht))) hlast
  refine hmain.trans ?_
  rw [show (4:ℝ) * (P25.Volume.cap d L.block.Dc : ℝ) *
      (((sites L z).card : ℝ) + (P16K3.Terminal.size q.1 : ℝ) + 1) =
      (4 * (((sites L z).card : ℝ) + (P16K3.Terminal.size q.1 : ℝ) + 1)) * C by
      dsimp [C]; ring]
  exact_mod_cast Nat.mul_le_mul_right C
    (show 2 * (sites L z).card + (4 + 2 * P16K3.Terminal.size q.1) ≤
       4 * ((sites L z).card + P16K3.Terminal.size q.1 + 1) by omega)

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

/-- Inflation assigned to a single receiving record. -/
def inflationAt (v : CanonPart d t) : ℝ :=
  D0.small hd ε / 128 * (((sites L₀ v).card : ℝ) +
    ((((D4.rows v.core.recd).getLast?.map fun q => P16K3.Terminal.size q.1).getD 0 : ℕ) : ℝ) + 1)

theorem inflationAt_nonneg (v : CanonPart d t) : 0 ≤ inflationAt hd Q ε h v := by
  unfold inflationAt
  have hs := D0.small_pos hd h
  positivity

theorem Context.inflationAt_eq (hc : Context L₀ p x w c) (ho : isOpt L₀ p x c)
    (hs : ∀ I ∈ c, EmptySource L₀ p x I) (hz : z ∈ records L₀ p c)
    (hq : Terminal z.core.recd q) :
    inflationAt hd Q ε h z = D0.small hd ε / 128 *
      (((sites L₀ z).card : ℝ) + (P16K3.Terminal.size q.1 : ℝ) + 1) := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  obtain ⟨B,idx,hi⟩ := hs I hI
  have hy : Source L₀ p x w (idx.val,I) :=
    ⟨idx.property.1,⟨B,idx.property.2,hi⟩,c,hc,ho,hI,hs⟩
  have he : (D4.rows I.recd).getLast? = some q := by
    have hl : D4.rows I.recd = (D4.rows I.recd).dropLast ++ [q] := (hy.last hq).1
    rw [hl,List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  change (D4.rows (canonPart L₀ p I).core.recd).getLast? = some q at he
  rw [inflationAt,he]
  rfl

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
