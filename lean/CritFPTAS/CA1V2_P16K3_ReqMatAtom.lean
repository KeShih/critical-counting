import CritFPTAS.CA1V2_P16K3_ReqGrouped
import CritFPTAS.CA1V2_P16K3_ReqMultiplicity
import CritFPTAS.CA1V2_P16K3_ReqLive
import CritFPTAS.CA1V2_P16K3_MatEnergy
import CritFPTAS.CA1V2_P7K_S2w_Frame

/-! Directional Z4 at a distinguished matrix occurrence.
A full atom fixes the unwired row up to a bounded dart multiplicity.
The radius pays a positive reserve for the row, including both arms. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altNamed altAgyR2
open Probe2Layout Probe2Layout.PTree SC.Words ConcreteD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (ht : 1 ≤ x.t) (w : Word d x.t)
  (hw : (x.P.bareRun w).isSome) (η : D6.Sample (plan hd Q ε h) p x) (b : ℕ → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "L₁" => (ShortLabel (d-1))
local notation "U₁" => (W2.CanonPart d x.t)
local notation "a₀" => (P7.ask x w hd)
local notation "a₂" => (aZ2 hd ε)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "g₀" => (CgZ4 hd ε)
local notation "K₁" => (qualified hd Q ε h p x w η)
local notation "R₁" => (actualLabel hd Q ε h p x w)
local notation "A₁" => (atom hd Q ε h p x w)
local notation "I₁" => (incidence hd Q ε h p x w)

def matData (e : P7.Entry d) (u : D4.Inc d) : Prop :=
  K₁ e ∧ e.2.1.ch = .mat ∧ e.2.1.term = .z4 ∧
  e.2.1.suppWin.card ≤ g₀ + 2*e.2.1.rho ∧
  ReqRich.displays x (a₀ e) (R₁ e) ∧
  P7K.S3w.Same u e.2 ∧
  ∃ j s, u ∈ D4.atSlot L₀ x w j j none s

local notation "M₁" => (matData hd Q ε h p x w η)

include ht hw in
theorem matData_of_part (hη : η.1 ∈ indepSets x.P.G x.P.S) {v : ℂ} (hv : v ∈ dom L₀)
    (a : D7.Cover L₀ p x) (H : Fin (x.t+1) → ℝ)
    (hr : 1 ≤ p.R) {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {I : Part d x.t} (hI : I ∈ c) (hD : I.recd.base.tkind = .D)
    (hP : partW hd Q ε h p x w η a v H (W2.canonPart L₀ p I) ≠ 0)
    {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) (hz : q.1.term = .z4) (hm : q.1.ch = .mat)
    {u : D4.Inc d} {j : ℕ} {s : Fin d}
    (hs : u ∈ D4.atSlot L₀ x w j j none s) (he : P7K.S3w.Same u q) :
    M₁ (I.recd,q) u := by
  obtain ⟨H₁,hj,_⟩ := P7K.S1.Geo.atSlot_shape x w hs
  have H₂ : P7K.S1.Geo.LegShape x w q.1.pos s q.1 := by
    rw [he.pos,hj]
    exact P7K.S1.Geo.LegShape.of_eq x w H₁ he.legs he.matIO he.ch
  obtain ⟨B,_,_,hn⟩ := (partW_splive hd Q ε h p x w η a v H hP q hq).2 hz
  exact ⟨qualified_of_part hd Q ε h p x ht w hw η hη hv a H hr hc hI hD hP hq hz,
    hm,hz,suppWin_le hd Q ε h p x w η v (I.recd,q) (Or.inr (Or.inr hm)) ⟨B,hn⟩,
    displays_of_part hd Q ε h p x ht w hw η hη hv a H hP hq hz hm ⟨s,H₂⟩,he,j,s,hs⟩

private theorem matArmLength {a : D8.Request x} {ℓ : L₁}
    (hl : inside hd ε x a ℓ) (hdp : ReqRich.displays x a ℓ) :
    (D4.mainLeg a.inc.1).length ≤ a.inc.1.rho + 2 ∧
    (D4.testLeg a.inc.1).length ≤ a.inc.1.rho + 2 := by
  have hlen {k : ℕ} {leg : List ℕ}
      (he : ℓ.routes[k]?.bind (D8.arm x (D8.tree x a)) = some leg) :
      leg.length ≤ a.inc.1.rho + 2 := by
    obtain ⟨z,hz,ha⟩ := Option.bind_eq_some_iff.mp he
    rw [altAgyR2.arm_length_eq x _ ha]
    exact Nat.add_le_add_right
      (allPos_slot_length_le hd x a.path a.idx _ z (hl.1 z (List.mem_of_getElem? hz))) 2
  refine ⟨hlen hdp.1,?_⟩
  unfold D4.testLeg
  cases hg : a.inc.1.legs[1]? with
  | none => exact hlen hdp.1
  | some γ => exact hlen (hdp.2.1.trans hg)

private theorem matEdges (r : RowD) (ht : r.traj = legsEdgeCount r)
    (hl : r.legs.length ≤ 2) :
    r.traj ≤ ((D4.mainLeg r).length-1) + ((D4.testLeg r).length-1) := by
  have he : r.traj ≤ (r.legs.flatMap legEdges).length := ht.le.trans (List.toFinset_card_le _)
  generalize hr : r.legs = ll at hl he
  unfold D4.testLeg D4.mainLeg
  rw [hr]
  match ll with
  | [] => simp at he; omega
  | [u] => simp [legEdges] at he ⊢; omega
  | [u,v] => simp [legEdges] at he ⊢; omega
  | _::_::_::_ => simp at hl

theorem matData_traj {e : P7.Entry d} {u : D4.Inc d} (he : M₁ e u) :
    e.2.1.traj ≤ 2 * e.2.1.rho + 2 := by
  obtain ⟨hk,_,_,_,hdp,hq,j,s,hu⟩ := he
  obtain ⟨h₁,h₂,_⟩ := Arms.atSlot x w L₀ j j none s hu
  have h₃ : e.2.1.traj = legsEdgeCount e.2.1 := by
    rw [hq.traj,h₁,legsEdgeCount,legsEdgeCount,hq.legs]
  have h₄ : e.2.1.legs.length ≤ 2 := hq.legs.symm ▸ h₂
  obtain ⟨hf,hs⟩ := matArmLength hd ε x
    (atom_price hd Q ε h p x w η (G := ∅) hk).1 hdp
  change (D4.mainLeg e.2.1).length ≤ e.2.1.rho + 2 at hf
  change (D4.testLeg e.2.1).length ≤ e.2.1.rho + 2 at hs
  exact (matEdges _ h₃ h₄).trans (by omega)

/-- Unwired alternatives, including the two orientations of the switch. -/
def matMultiplicity (d : ℕ) : ℕ := (2*(d+1)) * (2*(d+1)+1) * 2

private theorem matSlot {e : P7.Entry d} {u : D4.Inc d} (he : M₁ e u) :
    ∃ s : Fin d, u ∈ D4.atSlot L₀ x w e.2.1.pos e.2.1.pos none s ∧
      e.2.1.slot = some s.val := by
  obtain ⟨_,_,_,_,_,he,j,s,hs⟩ := he
  obtain ⟨_,hj,hslot,_⟩ := P7K.S1.Geo.atSlot_shape x w hs
  exact ⟨s,by rw [he.pos,hj]; exact hs,he.slot.trans hslot⟩

private theorem matDisplayed {e : P7.Entry d} {u : D4.Inc d}
    (he : M₁ e u) (ref : P7.Entry d) (href : K₁ ref)
    (ha : A₁ e = A₁ ref) :
    u.1.ch = .mat ∧ u.1.term = .z4 ∧ u.1.rho = ref.2.1.rho ∧
    ∃ recd, ReqRich.displays x ⟨w,recd,u,(a₀ ref).idx⟩ (R₁ ref) := by
  obtain ⟨hk,hm,hz,_,hdp,hq,_⟩ := he
  have hkey : key e = key ref := congrArg Prod.fst ha
  have hlabel : R₁ e = R₁ ref := congrArg (fun a => a.2.1) ha
  have hρ : e.2.1.rho = ref.2.1.rho := congrArg (fun a => a.2.2) ha
  have hp : e.2.1.pos = ref.2.1.pos := congrArg Prod.fst hkey
  have hs : e.2.1.slot = ref.2.1.slot := by
    rw [(key_slot hd Q ε h p x w η hk).1,(key_slot hd Q ε h p x w η href).1,hkey]
  have hi := directional_index_eq hd x w e ref hk.1 href.1 hp hs
  refine ⟨hq.ch.symm.trans hm,hq.term.symm.trans hz,hq.rho.symm.trans hρ,e.1,?_⟩
  rw [← hi,← hlabel]
  change ReqRich.displays x ⟨w,e.1,e.2,(a₀ e).idx⟩ (R₁ e) at hdp
  simp only [ReqRich.displays,D8.tree,D4.mainLeg,hq.legs,hq.rho,hq.alt] at hdp ⊢
  exact hdp

variable {ι : Type*}

theorem matAtom_card (S : Finset ι) (E : ι → P7.Entry d) (U : ι → D4.Inc d)
    (hE : ∀ i ∈ S, M₁ (E i) (U i)) (a : Atom d)
    (ha : a ∈ S.image (fun i => A₁ (E i))) :
    ((S.filter fun i => A₁ (E i) = a).image U).card ≤ matMultiplicity d := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨s,_,hs⟩ := matSlot hd Q ε h p x w η (hE i hi)
  refine ReqRich.display_card x L₀ w (E i).2.1.pos (E i).2.1.pos none s
    (a₀ (E i)).idx (E i).2.1.rho (R₁ (E i)) _ ?_
  intro q hq
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  obtain ⟨hj,ha⟩ := mem_filter.mp hj
  refine ⟨?_,matDisplayed hd Q ε h p x w η (hE j hj) (E i) (hE i hi).1 ha⟩
  obtain ⟨t,ht,ht'⟩ := matSlot hd Q ε h p x w η (hE j hj)
  have hp : (E j).2.1.pos = (E i).2.1.pos := congrArg (fun a => a.1.1) ha
  have hst : t = s := by
    have h' : ((E j).2.1.slot).getD 0 = ((E i).2.1.slot).getD 0 :=
      congrArg (fun a => a.1.2) ha
    rw [hs,ht'] at h'
    exact Fin.ext h'
  rw [hp,hst] at ht
  exact ht

/-- Full price exponent of a selected matrix root, with a positive
reserve for length, window and radius. -/
def matTilt (r : RowD) : ℝ := Real.exp (MatJoint.charge hd ε h r +
  8 * s₀ * ((2:ℝ) + r.traj + r.suppWin.card + r.rho) + a₂/8 * r.rho)

def matFactor : ℝ := Real.exp (s₀ * (14 * g₀ + 64))

include h in
private theorem matRates : 256*s₀ ≤ a₂ := by
  have hc : 0 < (D0.cap hd ε : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 97) (D0.cap_ge hd ε)
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hb := beta_le_tiny_log hd ε h
  unfold D0.small aZ2
  field_simp
  linarith only [hl,mul_le_mul_of_nonneg_right hb hc.le,mul_pos hl hc]

private theorem matCharge_le (r : RowD) (hz : r.term = .z4)
    (ht : r.traj ≤ 2 * r.rho + 2) (hw : r.suppWin.card ≤ g₀ + 2 * r.rho) :
    matTilt hd ε h r ≤ matFactor hd ε * Real.exp (a₂ / 2 * r.rho) := by
  have hA : (r.alt.map Prod.fst).getD 0 = r.suppWin.card := by
    cases ha : r.alt with
    | none => simp [RowD.suppWin,ha]
    | some pair =>
      obtain ⟨g,b⟩ := pair
      simp [RowD.suppWin,ha,Nat.card_Icc]
  have hK : r.kappa ≤ r.traj + r.suppWin.card + r.rho + 2 := by
    rw [← hA]
    cases ha : r.alt <;> simp [RowD.kappa,hz,ha] <;> omega
  have hδ : δK hd ε h ≤ s₀ := by
    unfold δK D0.source
    dsimp only
    refine (min_le_right _ _).trans ?_
    linarith only [D0.small_pos hd h]
  have hs := D0.small_pos hd h
  have hν := tube_le_small_div_16 hd ε h
  have ht' : (r.traj : ℝ) ≤ 2 * r.rho + 2 := by exact_mod_cast ht
  have hw' : (r.suppWin.card : ℝ) ≤ g₀ + 2 * (r.rho : ℝ) := by exact_mod_cast hw
  have hk' : (r.kappa : ℝ) ≤ r.traj + (r.suppWin.card:ℝ) + r.rho + 2 := by exact_mod_cast hK
  rw [matTilt,matFactor,← Real.exp_add,Real.exp_le_exp,MatJoint.charge,Terminal.size,hA]
  push_cast
  linarith only [hs,
    mul_le_mul_of_nonneg_right hδ (by positivity : (0:ℝ) ≤ r.suppWin.card + (1:ℝ)),
    mul_le_mul_of_nonneg_right hν (by positivity : (0:ℝ) ≤ r.kappa + (1:ℝ)),
    mul_le_mul_of_nonneg_left ht' hs.le,mul_le_mul_of_nonneg_left hw' hs.le,
    mul_le_mul_of_nonneg_left hk' hs.le,
    mul_le_mul_of_nonneg_right (matRates hd ε h) (Nat.cast_nonneg (α:=ℝ) r.rho),
    mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) g₀),
    mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) r.rho)]

theorem matAtom_tilt {e : P7.Entry d} {u : D4.Inc d} (he : M₁ e u) :
    matTilt hd ε h e.2.1 ≤ matFactor hd ε * atomWeight hd ε (A₁ e) := by
  have hs := matData_traj hd Q ε h p x w η he
  refine (matCharge_le hd ε h _ he.2.2.1 hs he.2.2.2.1).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
  exact le_add_of_nonneg_left (mul_nonneg (cZ8_pos hd ε g₀).le
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

private theorem matFibre (S : Finset ι) (E : ι → P7.Entry d) (U : ι → D4.Inc d)
    (hE : ∀ i ∈ S, M₁ (E i) (U i)) (F : ι → ℝ) (hF : ∀ i ∈ S, 0 ≤ F i)
    {K : ℝ} (hK : 0 ≤ K) (a : Atom d) (ha : a ∈ S.image (fun i => A₁ (E i)))
    (hf : ∀ u ∈ (S.filter fun i => A₁ (E i) = a).image U,
      ∑ i ∈ (S.filter fun i => A₁ (E i) = a).filter (fun i => U i = u), F i ≤ K) :
    (∑ i ∈ S.filter (fun i => A₁ (E i) = a), F i * matTilt hd ε h (E i).2.1) ≤
      matMultiplicity d * K * matFactor hd ε * atomWeight hd ε a := by
  let T := S.filter fun i => A₁ (E i) = a
  have ht : (∑ i ∈ T, F i) ≤ matMultiplicity d * K := by
    have hcard : ((T.image U).card : ℝ) ≤ matMultiplicity d := by
      exact_mod_cast matAtom_card hd Q ε h p x w η S E U hE a ha
    rw [← sum_fiberwise_of_maps_to (s := T) (t := T.image U) (g := U)
      (fun i hi => mem_image_of_mem _ hi)]
    exact (sum_le_sum hf).trans (by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hK)
  rw [mul_assoc (matMultiplicity d * K)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  rw [← he]
  exact mul_le_mul_of_nonneg_left (matAtom_tilt hd Q ε h p x w η (hE i hi)) (hF i hi)

include ht hw in
/-- Sum a distinguished matrix root over all directional slots. The
coefficient bound concerns each fixed unwired row and full atom.
It can include target choices and completions of its matrix cycle. -/
theorem grouped_mat_le (hb : Fits hd Q ε h x w b)
    (G : Finset U₁) (hG : ∀ u ∈ G, emission x u)
    (S : Finset ι) (E : ι → P7.Entry d) (U : ι → D4.Inc d)
    (hE : ∀ i ∈ S, M₁ (E i) (U i)) (F : ι → ℝ) (hF : ∀ i ∈ S, 0 ≤ F i)
    {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ a ∈ S.image (fun i => A₁ (E i)), ∀ u ∈ (S.filter fun i => A₁ (E i) = a).image U,
      ∑ i ∈ (S.filter fun i => A₁ (E i) = a).filter (fun i => U i = u), F i ≤ K) :
    (∑ i ∈ S, F i * matTilt hd ε h (E i).2.1 * I₁ G (E i)) ≤
      matMultiplicity d * K * matFactor hd ε * (total hd ε h * d * G.card) :=
  grouped_linear_of_sum hd Q ε h p x ht w hw η b hb G hG S E
    (fun i hi => (hE i hi).1) (fun i => F i * matTilt hd ε h (E i).2.1)
    (fun i hi => mul_nonneg (hF i hi) (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK) (Real.exp_pos _).le)
    (fun a ha => matFibre hd Q ε h p x w η S E U hE F hF hK a ha (hf a ha))

private theorem matUnwired {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {I : Part d x.t} (hI : I ∈ c) (hD : I.recd.base.tkind = .D)
    {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) (hm : q.1.ch = .mat) :
    ∃ j s, P7K.S2w.unw q ∈ D4.atSlot L₀ x w j j none s := by
  have hd' := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hI)).1
  obtain ⟨fs,wired,hf,hw',-,he⟩ := P7K.S1.mem_decorate.mp hd'
  rw [he] at hI
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hwF⟩ := P7K.S3w.forall₂_mem hw' hG
  obtain ⟨H,_,hfH⟩ := P7K.S3w.forall₂_mem hf hF
  obtain ⟨qs,hqs,rfl⟩ := P7K.S1.mem_wire.mp hwF
  obtain ⟨s,-,front,hfront,back,hback,rfl⟩ := P7K.S1.mem_frames.mp hfH
  change D4.kind (D4.terminal H) = .D at hD
  change q ∈ D4.rows (D4.project (D4.project (D4.skeleton p.R H s) (front ++ back)).base qs) at hq
  rw [P7K.S1.rows_project] at hq
  dsimp only at hqs
  rw [P7K.S1.rows_project] at hqs
  obtain ⟨r,hr,ha⟩ := P7K.S3w.forall₂_mem (P7K.S3w.product_map_iff.mp hqs) hq
  have hs := P7K.S3w.arrows_same ha
  rcases List.mem_append.mp hr with hr|hr
  · have hbad := hs.ch.trans (P7K.S1.stop_of_front hfront r hr)
    rw [hm] at hbad
    contradiction
  obtain ⟨v,htv⟩ : ∃ v, D4.terminal H = .wd v := by
    cases ht : D4.terminal H with
    | wd v => exact ⟨v,rfl⟩
    | ob => rw [ht] at hD; contradiction
  rw [htv] at hD
  obtain ⟨i,hi⟩ : ∃ i, v.st = .CD i := by
    cases ht : v.st <;> simp [D4.kind,kindOf,ht] at hD ⊢
  simp only [D4.terminalRows,htv,hi] at hback
  obtain ⟨q₀,hq₀,rfl⟩ := List.mem_map.mp hback
  have he : P7K.S2w.unw q = P7K.S2w.unw r := Prod.ext hs.1 hs.2
  rw [he,List.mem_singleton.mp hr,(P7K.S2w.atSlot_facts hq₀).1.1]
  exact ⟨i,s,hq₀⟩

include ht hw in
/-- Every actual live directional matrix change has a canonical unwired
representative in the slot menu. -/
theorem matData_actual (hη : η.1 ∈ indepSets x.P.G x.P.S) {v : ℂ} (hv : v ∈ dom L₀)
    (a : D7.Cover L₀ p x) (H : Fin (x.t+1) → ℝ)
    (hr : 1 ≤ p.R) {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {I : Part d x.t} (hI : I ∈ c) (hD : I.recd.base.tkind = .D)
    (hP : partW hd Q ε h p x w η a v H (W2.canonPart L₀ p I) ≠ 0)
    {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) (hz : q.1.term = .z4) (hm : q.1.ch = .mat) :
    M₁ (I.recd,q) (P7K.S2w.unw q) := by
  obtain ⟨j,s,hs⟩ := matUnwired hd Q ε h p x w hc hI hD hq hm
  exact matData_of_part hd Q ε h p x ht w hw η hη hv a H hr hc hI hD hP hq hz hm hs ⟨rfl,rfl⟩

/-- Extra direct-menu constant for the saturated stopped change. This
bound contains no occurrence of the activity parameter. -/
def stopChange : ℝ :=
  Real.exp (32 * s₀ * g₀) * (Real.exp 1 * zRadius hd ε h 0 * (rate hd ε h)⁻¹)

theorem stopChange_nn : 0 ≤ stopChange hd ε h :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg
    (mul_nonneg (Real.exp_pos _).le (zRadius_nn ..)) (inv_nonneg.mpr (rate_pos ..).le))

private theorem stopTilt {ij : D4.Span} {q : D4.Inc d}
    (hq : q ∈ D4.stopped L₀ x w ij) (hz : q.1.term = .z4) :
    q.1.kappa = 1 + q.1.rho := by
  unfold D4.stopped at hq
  dsimp only at hq
  split at hq
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    obtain ⟨tm,rh,qr,rfl⟩ := P7K.S3w.terms_form ht
    change tm = .z4 at hz
    subst tm
    simp [D4.annotate,D4.vacant,RowD.kappa,legsEdgeCount]
  · contradiction

private theorem stopTail_le (r : ℕ) :
    zWeightTail hd ε h r ≤ Real.exp 1 * zRadius hd ε h 0 * (rate hd ε h)⁻¹ := by
  have hν : ν₀ ≤ 1 := (D0.tube_le_forecastCap hd ε h).trans (min_le_left _ _)
  unfold zWeightTail
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (rate_pos hd ε h).le)
  refine le_trans (mul_le_of_le_one_right
    (mul_nonneg (Real.exp_pos _).le (zRadius_nn ..)) ?_)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hν) (zRadius_nn ..))
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg (aZ2_pos hd ε).le (by norm_num))) (Nat.cast_nonneg _))

theorem stopChange_row (J : IRec2 d) {ij : D4.Span} {q : D4.Inc d}
    (hq : q ∈ D4.stopped L₀ x w ij) (hz : q.1.term = .z4) :
    Real.exp (ν₀ * q.1.kappa) * edgeCap hd Q ε h p x w (J,q) ≤
      stopChange hd ε h * Real.exp (-(32*s₀*D5.stopGap J.base ij.1)) := by
  let j := D5.stopGap J.base ij.1
  obtain ⟨_,hp,_,hc,_⟩ := P7K.S4c.stopped_data L₀ x w hq
  have hcap : edgeCap hd Q ε h p x w (J,q) ≤
      zRestricted hd Q ε h p x w (J,q) * (rate hd ε h)⁻¹ := by
    simp only [edgeCap,hc,reduceCtorEq,if_false]
    exact (min_le_left _ _).trans (min_le_right _ _)
  unfold zRestricted at hcap
  dsimp only at hcap
  rw [hp] at hcap
  by_cases hj : j ≤ g₀ + 2*q.1.rho
  · rw [if_neg (fun H => H.2 hj)] at hcap
    have he : Real.exp (ν₀ * q.1.kappa) * edgeCap hd Q ε h p x w (J,q) ≤
        zWeight hd ε h q.1.rho := by
      rw [stopTilt hd Q ε h x w hq hz,zWeight,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcap.trans (mul_le_mul_of_nonneg_right
        (zEnvelope_le hd Q ε h p x w (J,q)) (inv_nonneg.mpr (rate_pos ..).le))) (Real.exp_pos _).le
    refine he.trans ((zWeight_le_affine hd ε h j q.1.rho hj).trans ?_)
    refine (mul_le_mul_of_nonneg_left (stopTail_le hd ε h _) (Real.exp_pos _).le).trans_eq ?_
    rw [stopChange,sub_eq_add_neg,Real.exp_add]
    dsimp only [j]
    ring
  · rw [if_pos ⟨hc,hj⟩,zero_mul] at hcap
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcap).trans
      (mul_nonneg (stopChange_nn ..) (Real.exp_pos _).le)

/-- For each stop there is at most one Z4 choice. Its decay is uniform
in the auxiliary radius and leaves the full gap exponent. -/
theorem stopChange_menu (J : IRec2 d) (ij : D4.Span) :
    (∑ q ∈ ((D4.stopped L₀ x w ij).toFinset.filter (fun q => q.1.term = .z4)),
      Real.exp (ν₀ * q.1.kappa) * edgeCap hd Q ε h p x w (J,q)) ≤
      stopChange hd ε h * Real.exp (-(32*s₀*D5.stopGap J.base ij.1)) := by
  let T := (D4.stopped L₀ x w ij).toFinset.filter (fun q => q.1.term = .z4)
  change (∑ q ∈ T, Real.exp (ν₀ * q.1.kappa) * edgeCap hd Q ε h p x w (J,q)) ≤ _
  rcases T.eq_empty_or_nonempty with he | ⟨q,hq⟩
  · rw [he,sum_empty]
    exact mul_nonneg (stopChange_nn ..) (Real.exp_pos _).le
  obtain ⟨hm,hz⟩ := mem_filter.mp hq
  have hs := List.mem_toFinset.mp hm
  have he : T = {q} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hq,fun r hr => ?_⟩
    obtain ⟨hm',hz'⟩ := mem_filter.mp hr
    exact ReqLayout.z4unique (List.mem_toFinset.mp hm') hs hz' hz
  rw [he,sum_singleton]
  exact stopChange_row hd Q ε h p x w J hs hz
end CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
end
