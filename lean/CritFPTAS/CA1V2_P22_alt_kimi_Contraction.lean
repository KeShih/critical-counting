import CritFPTAS.CA1V2_P22
import CritFPTAS.CA1V2_P22_alt_kimi_Budget

/-!
# CA-1 v2, P22 alternate schedule contraction

Separate the exact sparse-cell contraction from the spelling-depth
estimate.  The difference between the clipped schedule sum and the
contracted demand sum is precisely the sum of the over-depth terms.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.altKimi

open Finset AH AH.N ReadoutAsm CA2 SC.Phi P22
open D10 (Trial Code)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}

open Classical in
/-- The complete schedule value before the global spelling cutoff. -/
def untruncated (T : D11.Signs L p x) (es : List (Run.Event L p x)) : RPol :=
  if Run.survives es T ∧ ∀ a ∈ es, a.Valid then
    MvPolynomial.C (Run.cells es (D11.blank L p x)) *
      AH.setE1 (es.map fun a => a.term.pol).prod
  else 0

/-- `Run.total` is the depth-clipped untruncated value. -/
theorem total_eq_clip (T : D11.Signs L p x) (es : List (Run.Event L p x)) :
    Run.total es T = if (es.map Run.Event.length).sum ≤ depth L p x then
      untruncated T es else 0 := by
  classical
  unfold Run.total untruncated Run.permitted
  by_cases hl : (es.map Run.Event.length).sum ≤ depth L p x
  · rw [if_pos hl]
    by_cases hs : Run.survives es T
    · by_cases hv : ∀ a ∈ es, a.Valid
      · simp [hs, hl]
      · simp [hs, hv]
    · simp [hs]
  · rw [if_neg hl]
    simp [hl]

/-- Exact residual left by removing the depth guard after contraction. -/
theorem schedule_residual (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (u : Trace.Base L p x) (T : D11.Signs L p x)
    (hc : ((Run.schedules Q L p x w ρ u).map (untruncated T)).sum =
      RecordSum.demandSum Q L p x w ρ u T) :
    ((Run.schedules Q L p x w ρ u).map fun es => Run.total es T).sum -
        RecordSum.demandSum Q L p x w ρ u T =
      ((Run.schedules Q L p x w ρ u).map fun es =>
        if (es.map Run.Event.length).sum ≤ depth L p x then 0
        else -untruncated T es).sum := by
  classical
  rw [← hc]
  generalize Run.schedules Q L p x w ρ u = ss
  induction ss with
  | nil => simp
  | cons es ss ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_sub_add_comm, ih, total_eq_clip]
    split <;> ring

/-- Over-depth terms are high grade precisely when every nonzero
low-grade surviving schedule obeys the global spelling estimate. -/
theorem untruncated_mem_of_overdepth (Q : Quadrature d m) (w : Word d x.t)
    (ρ : Fin x.t → Fin m) (u : Trace.Base L p x) (T : D11.Signs L p x)
    (hdepth : ∀ es ∈ Run.schedules Q L p x w ρ u,
      Run.survives es T → (∀ a ∈ es, a.Valid) →
      Run.cells es (D11.blank L p x) ≠ 0 →
      AH.setE1 (es.map fun a => a.term.pol).prod ∉
        rd5i_I (H p x - D11.signCost L p x T) →
      (es.map Run.Event.length).sum ≤ depth L p x)
    (es : List (Run.Event L p x)) (he : es ∈ Run.schedules Q L p x w ρ u)
    (hl : depth L p x < (es.map Run.Event.length).sum) :
    untruncated T es ∈ rd5i_I (H p x - D11.signCost L p x T) := by
  classical
  unfold untruncated
  split
  · rename_i hs
    by_cases hc : Run.cells es (D11.blank L p x) = 0
    · simp [hc]
    by_cases hp : AH.setE1 (es.map fun a => a.term.pol).prod ∈
        rd5i_I (H p x - D11.signCost L p x T)
    · exact Ideal.mul_mem_left _ _ hp
    exact (hl.not_ge (hdepth es he hs.1 hs.2 hc hp)).elim
  · exact zero_mem _

/-- The sweep comparison follows from sparse-cell contraction and the
low-grade global depth estimate. -/
theorem sweep_of_contraction (Q : Quadrature d m) (w : Word d x.t)
    (ρ : Fin x.t → Fin m) (u : Trace.Base L p x) (T : D11.Signs L p x)
    (hc : ((Run.schedules Q L p x w ρ u).map (untruncated T)).sum =
      RecordSum.demandSum Q L p x w ρ u T)
    (hdepth : ∀ es ∈ Run.schedules Q L p x w ρ u,
      Run.survives es T → (∀ a ∈ es, a.Valid) →
      Run.cells es (D11.blank L p x) ≠ 0 →
      AH.setE1 (es.map fun a => a.term.pol).prod ∉
        rd5i_I (H p x - D11.signCost L p x T) →
      (es.map Run.Event.length).sum ≤ depth L p x) :
    sweepComparison Q L p x w ρ u T := by
  classical
  unfold sweepComparison
  rw [schedule_residual Q w ρ u T hc]
  apply list_sum_mem
  intro z hz
  obtain ⟨es, he, rfl⟩ := List.mem_map.mp hz
  split
  · exact zero_mem _
  · rename_i hl
    exact neg_mem (untruncated_mem_of_overdepth Q w ρ u T hdepth es he (by omega))

/-- The two inputs to `sweep_of_contraction`, packaged at one trace. -/
def ContractionInputs (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (u : Trace.Base L p x) (T : D11.Signs L p x) : Prop :=
  (((Run.schedules Q L p x w ρ u).map (untruncated T)).sum =
    RecordSum.demandSum Q L p x w ρ u T) ∧
  ∀ es ∈ Run.schedules Q L p x w ρ u,
    Run.survives es T → (∀ a ∈ es, a.Valid) →
    Run.cells es (D11.blank L p x) ≠ 0 →
    AH.setE1 (es.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L p x T) →
    (es.map Run.Event.length).sum ≤ depth L p x

theorem sweep_of_inputs (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (u : Trace.Base L p x) (T : D11.Signs L p x)
    (h : ContractionInputs (L := L) (p := p) (x := x) Q w ρ u T) :
    sweepComparison Q L p x w ρ u T :=
  sweep_of_contraction Q w ρ u T h.1 h.2

section RecordCharge

variable (w : Word d x.t)

include w in
/-- Every physical correction address has positive padded length. -/
theorem one_le_padLen (a : D7.SignAddr L p x) : 1 ≤ D11.padLen x a.val := by
  rcases a with ⟨⟨v, t⟩, ha⟩
  change (v, t) ∈ (univ : Finset x.V) ×ˢ
    (D7.names L p x).image (D7.spelling L.block.g) at ha
  obtain ⟨n, hn, he⟩ := mem_image.mp (mem_product.mp ha).2
  change D7.spelling L.block.g n = t at he
  let n' : Name L p x := ⟨n, hn⟩
  have hl := address_length (w := w) L p x n'
  change 1 ≤ t[1]?.getD 0
  rw [← he]
  change 1 ≤ D11.padLen x (D9.address L p x w n').val
  rw [hl]
  exact (iv L p x n').len_pos

include w in
theorem card_le_signCost (T : D11.Signs L p x) : T.card ≤ D11.signCost L p x T := by
  classical
  calc
    T.card = ∑ _a ∈ T, 1 := by simp
    _ ≤ ∑ a ∈ T, D11.padLen x a.val := sum_le_sum fun a _ => one_le_padLen w a
    _ = D11.signCost L p x T := rfl

/-- The linear charge against which a coded record's length must be
estimated. -/
def recordCharge (r : D11.Record L p x) : ℕ :=
  D8.zGrade r.parts + D11.signCost L p x r.neg

theorem one_le_recordCharge (hx : RecordSum.EmptyLaw L p x) (hw : x.P.live w)
    (r : D11.Record L p x) (hr : r ∈ D11.records L p x w) : 1 ≤ recordCharge r := by
  let s : Source L p x := ⟨w, hw, r, hr⟩
  have hs : 1 ≤ s.cost + s.neg.length := Source.positive (fun v hv => (hx v hv).2) s
  have hc := Nat.add_le_add (Nat.le_refl (D8.zGrade r.parts)) (card_le_signCost w r.neg)
  exact hs.trans (by simpa [s, Source.cost, Source.neg, recordCharge] using hc)

end RecordCharge

section Contour

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) {ε : ℝ} (hε : 0 < ε)

/-- The short-window scale is paid by the installed contour constant. -/
theorem shortScale_le_contour :
    D6.shortScale (plan hd Q ε hε) ≤ D0.contour hd ε := by
  have hshort : D6.shortScale (plan hd Q ε hε) =
      97 + 8 * (D0.neighbourGap hd + D0.firstTest hd + d + 1) := by
    unfold D6.shortScale plan ConcreteCA1.L.CmT
    rw [dif_pos hd]
  have hcap : 97 ≤ D0.cap hd ε := D0.cap_ge hd ε
  have hsite : D0.roles d + 1 ≤ D0.sitePrice d (D0.small hd ε) := by
    unfold D0.sitePrice
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hd_len : d ≤ D0.lengthPrice hd ε := by
    unfold D0.lengthPrice D0.padding
    unfold D0.roles at hsite
    omega
  have hm_ge : 97 + D0.firstTest hd + D0.neighbourGap hd + d + 1 ≤ D0.margin hd ε := by
    unfold D0.margin
    omega
  have hrad_ge : 2 * (D0.margin hd ε + 1) ≤ D0.radius hd ε := by
    unfold D0.radius
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hsteps_ge : 2 * (D0.margin hd ε + 1) + 1 ≤
      (D0.radius hd ε + 1) * ((d + 2) * (D0.roles d + 1) * (D0.layout hd ε).Dstar d + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hplates_pos : 1 ≤ 2 * ((D0.lengthPrice hd ε + 1) * ((D0.layout hd ε).Caux + 1)) + 1 := by
    omega
  unfold D0.contour
  dsimp only
  have h8 : 8 * (2 * (D0.margin hd ε + 1) + 1) ≤
      8 * (2 * ((D0.radius hd ε + 1) *
        ((d + 2) * (D0.roles d + 1) * (D0.layout hd ε).Dstar d + 1)) + 1) :=
    Nat.mul_le_mul_left 8 (by omega)
  have hfull : 8 * (2 * (D0.margin hd ε + 1) + 1) ≤
      8 * (2 * ((D0.radius hd ε + 1) *
        ((d + 2) * (D0.roles d + 1) * (D0.layout hd ε).Dstar d + 1)) + 1) *
        (2 * ((D0.lengthPrice hd ε + 1) * ((D0.layout hd ε).Caux + 1)) + 1) + 1 :=
    (h8.trans (Nat.le_mul_of_pos_right _ hplates_pos)).trans (Nat.le_succ _)
  omega

theorem shortDepth_le_contour (span : ℕ) :
    D6.shortScale (plan hd Q ε hε) * (1 + span) ≤ D0.contour hd ε * (1 + span) :=
  Nat.mul_le_mul_right _ (shortScale_le_contour hd Q hε)

/-- At the selected plan, depth is the contour constant times the
logarithmic retained-grade cutoff. -/
theorem depth_plan (p : Par) (x : Instc d) :
    depth (plan hd Q ε hε) p x = D0.contour hd ε * H p x := rfl

theorem depth_le_public (p : Par) (x : Instc d)
    (hx : OK (plan hd Q ε hε).K ε p x) :
    depth (plan hd Q ε hε) p x ≤ cutL p.CQ x.n x.s :=
  fits_depth hd Q ε hε p x hx

end Contour

#print axioms total_eq_clip
#print axioms schedule_residual
#print axioms untruncated_mem_of_overdepth
#print axioms sweep_of_contraction
#print axioms sweep_of_inputs
#print axioms one_le_padLen
#print axioms card_le_signCost
#print axioms one_le_recordCharge
#print axioms shortScale_le_contour
#print axioms shortDepth_le_contour
#print axioms depth_plan
#print axioms depth_le_public

end CritFPTAS.CA1V2J.altKimi
end
