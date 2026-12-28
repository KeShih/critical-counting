import CritFPTAS.CA1V2_P22K_Rows_cx_Bookings
import CritFPTAS.CA1V2_P22K_Rows_cx_Schedule

/-! # P22K. The ordered projection of a surviving record skeleton

The single-cell recurrence uses the unique consuming write forced by the identifier
test. Its center is known at issue time by the matching report. The chronological
order includes the four trials at the terminal site.

The sweep and single-witness availability hold unconditionally. For simultaneous
availability, an oversized batch would give a surviving schedule exceeding the
depth in B1. Thus `pieceRows_proof_cx` and the combined `pieceB_of_B1_cx` use
only the frozen B1 input. The independent price-based sufficient conditions
below connect the same result to dictionary estimates.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe)
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
open D11 (atSite)
open scoped Classical
variable {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {R : List (Run.Event L p x)} {T : D11.Signs L p x} {j : Des L p x}

variable {a : Probe x.V} {e : Early} {t : ℕ}

def runSlot (w : Word d x.t) (a : Probe x.V) (t : ℕ) (e : Early) : Slot → State → State
  | none => id
  | some (.f13,n) => freezeStep (D6.vertex x w n = a.center) (Z w a n) (F w a n)
  | some (.o13,n) => openStep (Z w a n) (F w a n)
  | some (.r14,n) => lateStep (active w a n) (Z w a n)
  | some (.rcd,n) => issue t e n

theorem frame_vertex (hw : x.P.live w) {k : Fin x.t} {b : Trial}
    {v : x.V} {G : Label p x → D11.Context x} (hf : P22.frame p x w k b = some (v,G)) :
    D6.vertex x w (D10.time k b) = v := by
  let a : Label p x := ⟨⟨0,Nat.zero_lt_succ _⟩,Fin.elim0⟩
  have he : (G a).site = v := by
    unfold P22.frame at hf
    split at hf
    · cases hf; rfl
    split at hf
    · obtain ⟨v',_,h⟩ := Option.map_eq_some_iff.mp hf
      cases h; rfl
    · contradiction
  rw [(Reports.frame_report p x w hw k b hf a).2] at he
  exact he

theorem run_record (h : Demand w R j a e t) (y : Run.Event L p x) (hy : y ∈ R)
    (hk : trialKind y.trial = .rcd) (ho : y.term.opens = []) :
    direct w j [y] = runSlot w a t e (slot w [y]) := by
  have he : slot w [y] = some (.rcd,atSite x w y.site) := by rw [← hk]; rfl
  rw [he,runSlot]
  funext G c o
  have hws := h.unique y hy
  have hkind : (loc j y).kind = .rcd := hk
  have hopen : (loc j y).opens = 0 := by simp [loc,ho]
  simp only [direct,isRcdEv,hk,decide_true,if_true,action,Loc.factor,Loc.effect,Loc.before,
    hkind,hws,hopen,issue]
  by_cases ht : atSite x w y.site = t
  · by_cases hi : c.1 = e <;> simp [ht,Run.change,consume,hi]
  · simp [ht]


theorem run_direct (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (h : Demand w R j a e t)
    (r : List (Run.Event L p x)) (hr : r ∈ frows Q L p x w ρ u R) :
    direct w j r = runSlot w a t e (slot w r) := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp ((fixRows_perm isRcd _ R hR).subset hs) with hm|hm
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    obtain ⟨rs,hrs,he'⟩ := mem_product_mem hR y hy
    obtain ⟨hrs',hk'⟩ := List.mem_filter.mp hrs
    have hrc := rcd_kind Q L p x w ρ u hrs' hk' he'
    rw [List.filter_cons_of_pos (by simp [okEv,isRcdEv,hrc]),List.filter_nil]
    apply run_record h y hy hrc
    obtain ⟨k,b,v,G,_,rfl⟩ := mem_rows Q L p x w ρ u hrs'
    have hb : trialKind b = .rcd := by rw [isRcd_offers] at hk'; simpa using hk'
    exact offers_rcd_opens Q L p x w ρ u hg k b hb v G y he'
  obtain ⟨hm,hb⟩ := List.mem_filter.mp hm
  obtain ⟨k,b,v,G,hf,rfl⟩ := mem_rows Q L p x w ρ u hm
  have hbr : trialKind b ≠ .rcd := by rw [isRcd_offers] at hb; simpa using hb
  rw [Run.offers,List.filter_cons_of_pos (by simp [okEv,Run.Event.Valid])]
  have he : ∀ r, direct w j (idle L p x b v :: r) =
      auxStep w j (D10.time k b) b := by
    intro r
    funext H c o
    simp only [direct,isRcdEv,idle,hbr,decide_false,Bool.false_eq_true,if_false,
      auxStep,frame_time hw hf,frame_vertex hw hf]
  unfold idle at he
  rw [he]
  change _ = runSlot w a t e (some (trialKind b,atSite x w v))
  rw [frame_time hw hf]
  cases hq : trialKind b with
  | f13 => exact freeze_step h.mem h.name hq _ _
  | o13 => exact open_step h.mem h.name hq _ _
  | r14 =>
    exact late_step h.mem h.name hq hw (Reports.time_le x k b) (h.seen.1.trans h.time) h.seen.2
  | rcd => exact (hbr hq).elim

theorem transfer_proof (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w) (ht : 1 ≤ x.t)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (hi : Ind T R = 1) : Transfer Q w ρ u R := by
  intro j hj
  obtain ⟨a,e,t,h⟩ := demand_exists hr hg hw ht hR hi hj
  have he : ∀ rs : List (List (Run.Event L p x)), rs ⊆ frows Q L p x w ρ u R →
      rs.foldr (direct w j) (fin (fullAt R j)) =
        (rs.map (slot w)).foldr (runSlot w a t e) (fin (fullAt R j)) := by
    intro rs
    induction rs with
    | nil => intro; rfl
    | cons r rs ih =>
      intro hs
      rw [List.map_cons,List.foldr_cons,List.foldr_cons,
        run_direct (by omega) hw hR h r (hs List.mem_cons_self),
        ih (fun _ ha => hs (List.mem_cons_of_mem _ ha))]
  rw [he _ (List.Subset.refl _),ordered hw ht hR,List.foldr_flatMap,h.charge]
  exact scan hw h.seen.1 h.time h.seen.2 h.src h.count h.late

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end


/-! # P22K. Rows for surviving record skeletons -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open RowsCX

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace RowsCX

/-- Restriction to exactly the surviving low-grade skeletons of `PieceRows`. -/
def Retained (P : ∀ {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}, Quadrature d m →
    Word d x.t → (Fin x.t → Fin m) → Trace.Base L p x → List (Run.Event L p x) → Prop) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (T : D11.Signs (plan hd Q ε h) p x),
      T ⊆ chosen (plan hd Q ε h) p x w univ →
      D11.signCost (plan hd Q ε h) p x T ≤ H p x →
      (T : Set (D7.SignAddr (plan hd Q ε h) p x)).Pairwise
        (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
      ∀ R ∈ D4.product ((rows Q (plan hd Q ε h) p x w ρ u).filter isRcd), Ind T R = 1 →
        AH.setE1 (R.map fun a => a.term.pol).prod ∉
          rd5i_I (H p x - D11.signCost (plan hd Q ε h) p x T) →
        P Q w ρ u R

def PieceAV1 : Prop := Retained fun _ w _ u R => AV1 w u (wD R)
def PieceAV2 : Prop := Retained fun _ w _ _ R => AV2 w (wD R)
def PieceBudget : Prop := Retained fun _ _ _ _ R => Budget (wD R)
def PieceTransfer : Prop := Retained fun Q w ρ u R => Transfer Q w ρ u R
def PieceSweep : Prop := Retained fun Q w ρ u R => Sweep Q _ _ _ w ρ u R
def PieceFactor : Prop := Retained fun Q w ρ u R => RowFactor Q _ _ _ w ρ u R

/-- A sufficient bound in the notation of the dictionary. This is the descriptor
part alone of the record cost, and uses the actual rank assigned by D11. -/
def PieceSpelling : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ s : altKimi.Source (plan hd Q ε h) p x, Issuable s → s.charge ≤ H p x →
      112 * ((D11.demands (plan hd Q ε h) p x s.v s.recd).map fun q =>
        (D11.spelling (plan hd Q ε h) p x q.1).length).sum ≤
          (plan hd Q ε h).charge * s.charge

end RowsCX

theorem pieceTransfer_proof : PieceTransfer := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hl
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have ht : 1 ≤ x.t := hx.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact transfer_proof hx.1 hg hw ht hR hI

theorem pieceRows_of_av (h₁ : PieceAV1) (h₂ : PieceAV2) : PieceRows := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hl
  have h1 := h₁ hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hl
  have h2 := h₂ hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hl
  exact ⟨rowFactor_of_av hd hw hR h1 h2, sweep_of_transfer hd hw hR h1
    (pieceTransfer_proof hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hl)⟩

namespace RowsCX
open scoped Classical

/-- It suffices to pay for the descriptors used together at one trial.
The bound for a single probe already deals with all batches of at most
512 distinct descriptors. -/
def LargeBatches {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
    (w : Word d x.t) (D : Finset (D11.Des L p x)) :=
  ∀ (k : Fin x.t) (b : D10.Trial) (zs : List (Atom L p x)), Fits w (D10.time k b) b D zs →
    512 < zs.length →
    (List.intercalate [Fin.last (d+1)] (zs.map (Atom.word w (D10.time k b)))).length ≤
      cutL p.CQ x.n x.s

def PieceLarge : Prop := Retained fun _ w _ _ R => LargeBatches w (wD R)

section
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  {p : Par} {x : Instc d} {w : Word d x.t}
local notation "L₀" => (plan hd Q ε h)

theorem batch_budget (hx : OK (L₀).K ε p x)
    {D : Finset (D11.Des L₀ p x)} {n : ℕ} {b : D10.Trial} {zs : List (Atom L₀ p x)}
    (hf : Fits w n b D zs) (hlen : zs.length ≤ 512) :
    Budget (zs.map Atom.j).toFinset := by
  let J := (zs.map Atom.j).toFinset
  have hj : J.card ≤ 512 := (List.toFinset_card_le _).trans (by simpa using hlen)
  have hh (j) (hm : j ∈ J) : 512 * (112 * j.2.1.val) ≤ cutL p.CQ x.n x.s := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    have hy := (hf.2 z hz).2
    rw [← (width_le hy).2]
    exact global_width hd Q ε h hx _ hy.2.1
  unfold Budget
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 512)
  rw [mul_sum]
  refine le_trans (sum_le_sum hh) ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hj

theorem av2_of_large (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    {D : Finset (D11.Des L₀ p x)} (hl : LargeBatches w D) : AV2 w D := by
  intro k b zs hz hn
  have hf : Fits w (D10.time k b) b D zs := ⟨hn,hz⟩
  rcases le_or_gt zs.length 512 with hlen|hlen
  · refine av2_of_budget hw (batch_budget hd Q ε h hx hf hlen) k b zs ?_ hn
    exact fun z hmem => ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hmem),(hz z hmem).2⟩
  · exact hl k b zs hf hlen

end
end RowsCX

theorem pieceAV2_of_large (hl : PieceLarge) : PieceAV2 := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hn
  exact av2_of_large hd Q ε h hx hw (hl hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hn)

theorem pieceAV1_proof_cx : PieceAV1 := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hl
  exact single_available hd Q ε h hx hw u _

theorem pieceSweep_proof_cx : PieceSweep := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hl
  exact sweep_of_transfer hd hw hR (single_available hd Q ε h hx hw u _)
    (pieceTransfer_proof hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hl)

theorem pieceFactor_of_av2 (h₂ : PieceAV2) : PieceFactor := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hl
  exact rowFactor_of_av hd hw hR (single_available hd Q ε h hx hw u _)
    (h₂ hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hl)

theorem pieceRows_of_av2 (h₂ : PieceAV2) : PieceRows :=
  pieceRows_of_av pieceAV1_proof_cx h₂

/-- Any batch violating the public bit limit would allow a schedule
longer than the B1 depth, even if some requested weights vanish. -/
theorem pieceAV2_proof_cx (hB1 : PieceB1) : PieceAV2 := by
  classical
  intro d m hd Q ε h p x hx w hw ρ u T hs hc hp R hR hi hl k b zs hall hnd
  let L := plan hd Q ε h
  let n := D10.time k b
  have hn : n ≤ x.t := Reports.time_le x k b
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have ht : 1 ≤ x.t := hx.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hz : Fits w n b (wD R) zs := ⟨hnd,hall⟩
  apply (tariff_length (zs := zs) (b := b) hw hn (fun z hm => (hall z hm).2)
    (fun z hm => (small_item hd Q ε h hx (hall z hm).2).2)).trans
  by_contra! hov
  obtain ⟨ys,hsub,hfull,hpaid,hbig⟩ := select_full hd Q ε h hx ρ hc hR hi hl hz hov
  let P := (ys.map Atom.j).toFinset
  obtain ⟨S,hS,hpre,hlen,hids,hneg,hpol,haddr⟩ :=
    reset_rows (Q := Q) (ρ := ρ) (u := u) hx.1 hg hw (flagsAt w n P) (List.Subset.refl _) hR
  have hiS : Ind T S = 1 := by
    unfold Ind at hi ⊢
    simpa only [hids,hneg] using hi
  have hlS : AH.setE1 (S.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T) := by
    obtain ⟨f,hf⟩ := hpol
    intro hmem
    apply hl
    rw [hf,map_mul]
    exact Ideal.mul_mem_right _ _ hmem
  have haddr' : wD S = wD R := congrArg List.toFinset haddr
  have hys (z) (hm : z ∈ ys) : z.j ∈ wD S ∧ z.allowed w n b := by
    rw [haddr']
    exact hall z (hsub.subset hm)
  have hP : P ⊆ wD S := by
    intro j hj
    obtain ⟨z,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact (hys _ hm).1
  have hclear (z) (hm : z ∈ ys) :
      z.j ∈ S.flatMap (fun y => y.term.full) ∧
      D11.near13 x w z.a = 1 ∧ D11.near14 x w z.a = 1 := by
    obtain ⟨hj,hz'⟩ := hys _ hm
    obtain ⟨y,hy,_,_,_,_,hy'⟩ := ready_at hpre hj
    obtain ⟨hm',hc'⟩ := hy' _ hz'.2.1 hz'.2.2.1 (hfull _ hm)
    exact ⟨List.mem_flatMap.mpr ⟨_,hy,hm'⟩,hc'⟩
  have hf : ∀ j ∈ P, j ∈ S.flatMap (fun y => y.term.full) := by
    intro j hj
    obtain ⟨z,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact (hclear _ hm).1
  have hgood : GoodBatch w n (wD S) ys := by
    refine ⟨(hsub.map Atom.j).nodup hnd,hpaid,?_⟩
    intro z hm
    obtain ⟨hj,hz'⟩ := hys _ hm
    obtain ⟨a,e,t,hd'⟩ := demand_exists hx.1 hg hw ht hS hiS hj
    have he : a = z.a := desc_injective L p x hd'.mem hz'.2.1 hd'.name hz'.2.2.1
    subst a
    refine ⟨hj,(small_item hd Q ε h hx hz').2,?_⟩
    intro i b' ht'
    refine backup_good hw hn hz' (hfull _ hm) ?_ ?_ (hclear _ hm).2 ht'
    · rw [center_eq hz'.2.2.1]
      exact hd'.seen.1.trans hd'.time
    · rw [center_eq hz'.2.2.1]
      exact hd'.seen.2
  obtain ⟨es,hes,hslots,A,hperm,hA⟩ :=
    book_rows (Q := Q) (ρ := ρ) hd hw (single_available hd Q ε h hx hw u (wD S)) hgood (List.Subset.refl _) hS
  have he : Timed w es := by
    have horder := ordered hw ht hS
    rw [frows,slot_fix (List.Subset.refl _) hS] at horder
    exact hslots.trans horder
  have hcheck := schedule_check hx.1 hg hw ht hS hiS hlS hn hgood.1 hpre hP hf
    hes he hperm hA (hB1 hd Q ε h p x hx w hw ρ u T hs hc hp)
  rw [hlen] at hcheck
  exact hbig.not_ge hcheck

/-- The only input is the depth theorem already needed for PieceB. -/
theorem pieceRows_proof_cx (hB1 : PieceB1) : PieceRows :=
  pieceRows_of_av pieceAV1_proof_cx (pieceAV2_proof_cx hB1)

theorem pieceB_of_B1_cx (hB1 : PieceB1) : PieceB :=
  pieceB_of_B1_rows hB1 (pieceRows_proof_cx hB1)

theorem pieceRows_of_large (hl : PieceLarge) : PieceRows :=
  pieceRows_of_av2 (pieceAV2_of_large hl)

theorem pieceRows_of_factor (hf : PieceFactor) : PieceRows := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hl
  exact ⟨hf hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hl,
    pieceSweep_proof_cx hd Q ε h p x hx w hw ρ u T hs hc hp R hR hI hl⟩

theorem pieceAV1_of_budget (hc : PieceBudget) : PieceAV1 := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl
  have hstep : 1 ≤ (plan hd Q ε h).stepRadius := by
    change 1 ≤ D0.radius hd ε
    unfold D0.radius
    exact Nat.succ_le_of_lt (by positivity)
  exact av1_of_budget hd hw hstep (hc hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl) u

theorem pieceAV2_of_budget (hc : PieceBudget) : PieceAV2 := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl
  exact av2_of_budget hw (hc hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl)

theorem pieceRows_of_budget (hc : PieceBudget) : PieceRows :=
  pieceRows_of_av (pieceAV1_of_budget hc) (pieceAV2_of_budget hc)

theorem pieceBudget_of_price (hc : PiecePrice) : PieceBudget := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl
  have hblock : 1 ≤ (plan hd Q ε h).block.g :=
    le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  exact budget_of_local hblock hg hR hI hl (hc hd Q ε h p x hx) (fits_depth hd Q ε h p x hx)

theorem pieceRows_of_price (hc : PiecePrice) : PieceRows :=
  pieceRows_of_budget (pieceBudget_of_price hc)

theorem pieceRows_of_spelling (hc : PieceSpelling) : PieceRows := by
  apply pieceRows_of_price
  intro d m hd Q ε h p x hx s hs hret
  exact (demandCost_le s).trans (hc hd Q ε h p x hx s hs hret)


/-- A single local receipt budget covers both the schedule and its record-only
skeleton. This route does not need a separate rank or tour assumption for B2. -/
theorem pieceSpelling_of_local (hl : B1.CX.PieceLocal) : PieceSpelling := by
  intro d m hd Q ε h p x hx s hc hs
  have hz := hl hd Q ε h p x hx s hc hs
  unfold B1.CX.receiptCost at hz
  change 112 * B1.CX.bits s.v s.recd ≤ _
  omega

theorem pieceRows_of_local (hl : B1.CX.PieceLocal) : PieceRows :=
  pieceRows_of_spelling (pieceSpelling_of_local hl)

theorem pieceB_of_local (hl : B1.CX.PieceLocal) : PieceB :=
  pieceB_of_B1_rows (B1.CX.pieceB1_of_local hl) (pieceRows_of_local hl)

theorem pieceB_of_tour_rank {A : B1.CX.Allowance}
    (ht : B1.CX.PieceTour A) (hr : B1.CX.PieceRank A) : PieceB :=
  pieceB_of_local (B1.CX.local_of_paid (B1.CX.paid_of_tour_rank ht hr))

theorem pieceB_of_row_estimates {C : B1.CX.Rate}
    (ht : B1.CX.RowTour C) (hc : B1.CX.RowPrefixes C) : PieceB :=
  pieceB_of_tour_rank (B1.CX.tour_of_rows ht) (B1.CX.rank_of_prefixes hc)

namespace RowsCX
open B1.CX

/-- The amount left for all binary change ranks after paying the window estimate.
Only the sum over the deduplicated demands of a retained coded record matters. -/
def rankLimit : Allowance :=
  fun {_} {L} {_} {_} s => L.charge * s.charge / 128

theorem rankLimit_of_rows (hr : PieceRank (allocation rankRate)) :
    PieceRank rankLimit := by
  intro d m hd Q ε h p x hx s he hs
  have hw := windows_paid hd Q ε h hx.1 s
  have hh := hr hd Q ε h p x hx s he hs
  change rankBits s.v s.recd ≤ allocation rankRate s at hh
  change rankBits s.v s.recd ≤ (plan hd Q ε h).charge * s.charge / 128
  omega

theorem spelling_of_rank (hr : PieceRank rankLimit) : PieceSpelling := by
  intro d m hd Q ε h p x hx s he hs
  have hw := windows_paid hd Q ε h hx.1 s
  have hh := hr hd Q ε h p x hx s he hs
  change rankBits s.v s.recd ≤ (plan hd Q ε h).charge * s.charge / 128 at hh
  have hb := bits_bound s.v s.recd
  have hm := windows_le s.v s.recd
  change 112 * bits s.v s.recd ≤ _
  omega

end RowsCX

theorem pieceRows_of_rank (hr : B1.CX.PieceRank rankLimit) : PieceRows :=
  pieceRows_of_spelling (spelling_of_rank hr)

theorem pieceRows_of_prefixes (hc : B1.CX.RowPrefixes rankRate) : PieceRows :=
  pieceRows_of_rank (rankLimit_of_rows (B1.CX.rank_of_prefixes hc))

theorem pieceRows_of_long (hl : B1.CX.PieceLong) : PieceRows :=
  pieceRows_of_prefixes (B1.CX.rows_of_long hl)

theorem pieceB_of_tour_long (ht : B1.CX.RowTour B1.CX.rate)
    (hl : B1.CX.PieceLong) : PieceB :=
  B1.CX.pieceB_of_tour_long_rows ht hl (pieceRows_of_long hl)

namespace RowsCX

/-- A numerical interface between the choice of dictionary and all the
remaining proofs. Neither the suspension of higher grades nor a bound
on the total length of the record code is needed at the revised indices. -/
def Tariff (spell : ∀ {d : ℕ} (_L : Plan d) (_p : Par) (x : Instc d),
    D11.Probe x.V → D5.Bits) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d), 1 ≤ p.R →
      ∀ s : altKimi.Source (plan hd Q ε h) p x,
        4096 * ((D11.demands (plan hd Q ε h) p x s.v s.recd).map fun z =>
          (spell (plan hd Q ε h) p x z.1).length).sum ≤ (plan hd Q ε h).charge * s.charge

theorem level_tariff : Tariff B1.CX.ByPrice.spelling := by
  intro d m hd Q ε h p x hR s
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact (Nat.mul_le_mul_left 4096
    (B1.CX.ByPrice.record_bits hR hg (P7.delta_le hd Q ε h) s)).trans
      (windows_paid hd Q ε h hR s)

theorem spelling_of_tariff (ht : Tariff D11.spelling) : PieceSpelling := by
  intro d m hd Q ε h p x hx s _ _
  exact (Nat.mul_le_mul_right _ (by decide : 112 ≤ 4096)).trans (ht hd Q ε h p x hx.1 s)

end RowsCX

/-- Assembly for the level-ordered spelling. The equality isolates the
definition change and is deliberately explicit for the frozen D11. -/
theorem pieceRows_of_level_order (he : @D11.spelling = @B1.CX.ByPrice.spelling) :
    PieceRows := by
  apply pieceRows_of_spelling
  apply spelling_of_tariff
  rw [he]
  exact level_tariff

namespace RowsCX

def PieceActive : Prop := Retained fun _ w _ _ R => ActiveFits w (wD R)

/-- Quantify only over large, nonzero batches at actual auxiliary trials. -/
def LargeTest (P : ∀ {d : ℕ} {L : Plan d} {p : Par} {x : Instc d},
    Word d x.t → ℕ → List (Atom L p x) → Prop) : Prop :=
  Retained fun {_ _} {_} {p} {x} _ w _ _ R =>
    ∀ k b v G, P22.frame p x w k b = some (v,G) → trialKind b ≠ .rcd →
      ∀ zs, Fits w (D10.time k b) b (wD R) zs → (∀ z ∈ zs, z.val w (D10.time k b) ≠ 0) →
        512 < zs.length → P w (D10.time k b) zs

def PieceActiveLarge : Prop :=
  LargeTest fun {d} {_} {p} {x} w n zs =>
    (List.intercalate [Fin.last (d+1)] (zs.map (Atom.word w n))).length ≤ cutL p.CQ x.n x.s

def payload {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
    (spell : D11.Probe x.V → D5.Bits) (zs : List (Atom L p x)) :=
  (zs.map fun z => (spell z.a).length).sum

/-- The rank cost in excess of the level-ordered dictionary, summed over
a simultaneous batch. The subtraction is taken after summation. -/
def excess {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} (zs : List (Atom L p x)) :=
  payload (D11.spelling L p x) zs - payload (B1.CX.ByPrice.spelling L p x) zs

def PieceExcess : Prop :=
  LargeTest fun {_} {_} {p} {x} _ _ zs => 128 * excess zs ≤ cutL p.CQ x.n x.s

theorem level_batch :
    LargeTest fun {_} {L} {p} {x} _ _ zs =>
      4096 * payload (B1.CX.ByPrice.spelling L p x) zs ≤ cutL p.CQ x.n x.s := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl k b v G hf hb zs hz ha hn
  have hg₁ : 1 ≤ (plan hd Q ε h).block.g :=
    le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  unfold payload
  rw [← List.sum_map_mul_left]
  refine trial_price (fun a => 4096 * (B1.CX.ByPrice.spelling (plan hd Q ε h) p x a).length)
    hg₁ hg hR hI hl ?_ (fits_depth hd Q ε h p x hx) hz
  intro s _ _
  rw [List.sum_map_mul_left]
  exact level_tariff hd Q ε h p x hx.1 s

theorem active_of_excess (he : PieceExcess) : PieceActiveLarge := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl k b v G hf hb zs hz ha hn
  have hu := he hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl k b v G hf hb zs hz ha hn
  have ht := level_batch hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl k b v G hf hb zs hz ha hn
  unfold excess at hu
  have hbud : Budget (zs.map Atom.j).toFinset := by
    unfold Budget
    rw [List.sum_toFinset _ hz.1,List.map_map]
    have heq : (zs.map ((fun j : D11.Des (plan hd Q ε h) p x => 112 * j.2.1.val) ∘ Atom.j)) =
        (zs.map fun z => 112 * (D11.spelling (plan hd Q ε h) p x z.a).length) := by
      apply List.map_congr_left
      intro z hm
      exact congrArg (112 * ·) (width_le (hz.2 _ hm).2).2.symm
    rw [heq,List.sum_map_mul_left]
    change 112 * payload (D11.spelling (plan hd Q ε h) p x) zs ≤ _
    omega
  exact av2_of_budget hw hbud k b zs
    (fun z hm => ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hm),(hz.2 z hm).2⟩) hz.1

end RowsCX

theorem pieceRows_iff_active : PieceRows ↔ PieceActive := by
  constructor
  · intro hrow d m hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl
    exact (factor_iff hd hw hR (single_available hd Q ε h hx hw u _)).mp
      (hrow hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl).1
  intro hact
  apply pieceRows_of_factor
  intro d m hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl
  exact (factor_iff hd hw hR (single_available hd Q ε h hx hw u _)).mpr
    (hact hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl)

theorem pieceRows_iff_large : PieceRows ↔ PieceActiveLarge := by
  rw [pieceRows_iff_active]
  constructor
  · intro H d m hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl k b v G hf hb zs hz ha _
    exact H hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl k b v G hf hb zs hz ha
  intro H d m hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl k b v G hf hb zs hz ha
  rcases le_or_gt zs.length 512 with hlen|hlen
  · exact av2_of_budget hw (batch_budget hd Q ε h hx hz hlen) k b zs
      (fun z hm => ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hm),(hz.2 z hm).2⟩) hz.1
  · exact H hd Q ε h p x hx w hw ρ u T hs hg hp R hR hI hl k b v G hf hb zs hz ha hlen

theorem pieceRows_of_excess (he : PieceExcess) : PieceRows :=
  pieceRows_iff_large.mpr (active_of_excess he)

end CritFPTAS.CA1V2J.P22.K.B2
end
