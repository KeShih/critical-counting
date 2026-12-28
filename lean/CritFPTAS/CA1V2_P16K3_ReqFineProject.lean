import CritFPTAS.CA1V2_P16K3_ReqFineStatic
import CritFPTAS.CA1V2_P16K3_ReqFinePaid
import CritFPTAS.CA1V2_P16K3_ReqNodeRows
import CritFPTAS.CA1V2_P16K3_ReqForeRows
import CritFPTAS.CA1V2_P16K3_ReqRoleRows
import CritFPTAS.CA1V2_P16K3_ReqCodeMass

/-! # Projecting an actual short terminal to the clipped row of its role

The price retains the alternative length and the correction depth.  At a
change the latter is the actual radius.  The name span is charged once to
its own role, and the saturated self-loop uses just one edge cap. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3
open private ReqFine.role_wire from CritFPTAS.CA1V2_P16K3_ReqFineStatic
open private ReqRead.UTerm ReqRead.slot_uTerm from CritFPTAS.CA1V2_P16K3_ReqArm
namespace ReqFine
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead P7K
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d t m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (H : Fin (x.t+1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "β₀" => (D0.beta hd ε)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "M₀" => MatJoint.length
local notation "U₀" => (MatJoint.uCoef hd ε h)
local notation "Z₀" => (ReqFine.price hd ε h)

def shortC : ℝ := 1 + U₀ + Z₀

theorem shortC_nn : 0 ≤ shortC hd ε h :=
  add_nonneg (add_nonneg zero_le_one (MatJoint.uCoef_nn hd ε h)) (price_nn hd ε h)

/-- Plug in the geometric arm weight and the two remaining summable lengths. -/
def shortPay (span : ℕ) (q : D4.Inc d) : ℝ :=
  shortC hd ε h * Real.exp (s₀ / 2 * (span : ℝ)) * ((d:ℝ)⁻¹)^(M₀ q.1) *
    Real.exp (19 * β₀ * (M₀ q.1 : ℝ) -
      8 * σ₀ * (((slotCode q).2.1 : ℝ) + (slotCode q).2.2))

theorem shortPay_nn (span : ℕ) (q : D4.Inc d) : 0 ≤ shortPay hd ε h span q :=
  mul_nonneg (mul_nonneg (mul_nonneg (shortC_nn hd ε h) (Real.exp_pos _).le)
    (pow_nonneg (by positivity) _)) (Real.exp_pos _).le

theorem short_indices (q : D4.Inc d) :
    (slotCode q).2.1 = q.1.suppWin.card ∧
    (slotCode q).2.2 = (if q.1.term = .z4 then q.1.rho else MatJoint.uDepth q.1.term) ∧
    ∀ span : ℕ, shortPay hd ε h span q =
      shortC hd ε h * Real.exp (s₀ / 2 * (span : ℝ)) * ((d:ℝ)⁻¹)^(M₀ q.1) *
        Real.exp (19 * β₀ * (M₀ q.1 : ℝ) - 8 * σ₀ *
          ((q.1.suppWin.card:ℝ) +
            ((if q.1.term = .z4 then q.1.rho else MatJoint.uDepth q.1.term : ℕ):ℝ))) := by
  have h₁ : (slotCode q).2.1 = q.1.suppWin.card := by
    cases hq : q.1.alt <;> simp [slotCode,RowD.suppWin,hq,Nat.card_Icc]
  have h₂ : (slotCode q).2.2 =
      (if q.1.term = .z4 then q.1.rho else MatJoint.uDepth q.1.term) := by
    cases hq : q.1.term <;> simp [slotCode,ReqRead.depth,hq,MatJoint.uDepth]
  exact ⟨h₁,h₂,fun span => by rw [shortPay,h₁,h₂]⟩

/-- The data needed for the prefix estimate and the price agree before
wiring, after clipping and on the bare row. -/
theorem short_core (q : D4.Inc d) :
    let u := ReqRole.core (ReqRole.clip q)
    slotCode u = slotCode q ∧ M₀ u.1 = M₀ q.1 ∧
    MatJoint.common u.1 = MatJoint.common q.1 ∧
    D4.mainLeg u.1 = D4.mainLeg q.1 ∧ D4.testLeg u.1 = D4.testLeg q.1 ∧
    u.1.term = q.1.term ∧ u.1.rho = q.1.rho ∧ u.1.alt = q.1.alt ∧
    u.1.slot = q.1.slot ∧ u.1.ch = q.1.ch ∧ u.2.wd = q.2.wd ∧
    ((d:ℝ)⁻¹)^(M₀ u.1) = ((d:ℝ)⁻¹)^(M₀ q.1) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem shortPay_core (span : ℕ) (q : D4.Inc d) :
    shortPay hd ε h span (ReqRole.core (ReqRole.clip q)) = shortPay hd ε h span q := rfl

theorem shortPay_clip (span : ℕ) (q : D4.Inc d) :
    shortPay hd ε h span (ReqRole.clip q) = shortPay hd ε h span q := rfl

theorem shortPay_mode (span : ℕ) (q : D4.Inc d) {R T a : ℕ} {code : ReqRead.DemandCode}
    (hr : (D4.mainLeg q.1).length - 1 = R)
    (ht : (D4.testLeg q.1).length - 1 = T)
    (ha : MatJoint.common q.1 = a) (hc : slotCode q = code) :
    shortPay hd ε h span (ReqRole.core (ReqRole.clip q)) =
      shortC hd ε h * Real.exp (s₀ / 2 * (span : ℝ)) * ((d:ℝ)⁻¹)^(R+T-a) *
        Real.exp (19 * β₀ * ((R+T-a : ℕ) : ℝ) - 8 * σ₀ * ((code.2.1:ℝ) + code.2.2)) := by
  rw [shortPay_core, shortPay, MatJoint.length, hr, ht, ha, hc]

variable {c : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d}

private theorem mem_ordered (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) :
    (I.recd,q) ∈ P7.ordered x c :=
  List.mem_flatMap.mpr ⟨I,hI,List.mem_map.mpr ⟨q,hq,rfl⟩⟩

theorem short_cases (hc : c ∈ C₀) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hs : D4.short q.1) :
    let z := ReqRole.clip q
    z.1.term = .static ∨ z.1.term = .u2lo ∨ z.1.term = .u2hi (slotCode z).2.2 ∨
      (z.1.term = .z4 ∧ z.1.rho = (slotCode z).2.2) := by
  have hch : D4.demand q.1 ∨ q.1.ch = .mat := by
    cases he : q.1.ch <;> simp [D4.short,D4.demand,he] at hs ⊢
  have ht : q.1.term = .static ∨ q.1.term = .u2lo ∨
      (∃ n, q.1.term = .u2hi n) ∨ q.1.term = .z4 := by
    by_cases hz : q.1.term = .z4
    · exact .inr (.inr (.inr hz))
    obtain ⟨_,_,_,_,u,hu,he⟩ := ReqFine.role_wire hd Q ε h p x w hc (mem_ordered x hI hq) hch
    have hterm : q.1.term = u.1.term := he.term
    have hchn : q.1.ch = u.1.ch := he.ch
    have hz' : u.1.term ≠ .z4 := fun h => hz (hterm.trans h)
    rw [hterm]
    rcases hch with hch | hch
    · have hu' : D4.demand u.1 := by simpa only [D4.demand,hchn] using hch
      rcases ReqRead.slot_uTerm hu hu' hz' with h | h | h
      · exact .inl h
      · exact .inr (.inl h.1)
      · exact .inr (.inr (.inl h))
    · rcases (MatJoint.atSlot_U hu (hchn.symm.trans hch) hz').2 with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
  rcases ht with h | h | ⟨n,h⟩ | h <;> simp [ReqRole.clip,slotCode,ReqRead.depth,h]

theorem short_actual (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η)
    (hc : c ∈ C₀) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hs : D4.short q.1)
    (hused : q.1.term = .z4 → ∃ B, unitChange L₀ p x η (P7.ask x w hd (I.recd,q)) B v ≠ 0) :
    ReqFore.raise hd ε h q.1 * ReqFore.row hd Q ε h p x w η H (I.recd,q) ≤
      shortPay hd ε h I.recd.base.term.span (ReqRole.clip q) := by
  have hch : D4.demand q.1 ∨ q.1.ch = .mat := by
    cases he : q.1.ch <;> simp [D4.short,D4.demand,he] at hs ⊢
  have he := mem_ordered x hI hq
  have hpos := D0.small_pos hd h
  have hC := shortC_nn hd ε h
  have hu := MatJoint.uCoef_nn hd ε h
  have hz₀ := price_nn hd ε h
  have hpow : 0 ≤ ((d:ℝ)⁻¹)^(M₀ q.1) := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _
  rw [shortPay_clip,(short_indices hd ε h q).2.2]
  by_cases hz : q.1.term = .z4
  · obtain ⟨_,_,_,_,u,hm,heq⟩ := ReqFine.role_wire hd Q ε h p x w hc he hch
    have hprice := edge_live hd Q ε h p x w I.recd q hm heq hch hz η v (hused hz)
    simp only [ReqFore.row,offPrice,if_pos hz,one_mul]
    refine hprice.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_right _ hpow
    exact (le_add_of_nonneg_left (add_nonneg zero_le_one hu)).trans
      (le_mul_of_one_le_right hC (Real.one_le_exp (by positivity)))
  · have hprice := static_decay hd Q ε h p x w η H hr ht hw hη hc he hch hz
    simp only [ReqFore.row,if_neg hz,mul_one]
    refine hprice.trans ?_
    have hle : ReqRead.foreLen I.recd q ≤ I.recd.base.term.span := by
      unfold ReqRead.foreLen
      split <;> simp
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_right _ hpow
    refine mul_le_mul ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hz₀))
      ?_ (Real.exp_pos _).le hC
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (by positivity))

variable (α : ℝ) (G : Finset (CanonPart d x.t))
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α)
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "f₀" => (canonPart L₀ p)
local notation "D₀" => (nodeRow hd Q ε h p x w η α G)

/-- The tilt here excludes the kappa factor already present in nodeRow. -/
def residual (r : RowD) : ℝ :=
  Real.exp (ν₀ + 8 * σ₀ * ((r.suppWin.card:ℝ) + 2) + s₀ * (2 + (r.traj:ℝ)))

theorem saturated (e : P7.Entry d) :
    residual hd ε h e.2.1 * D₀ False e =
      ReqFore.raise hd ε h e.2.1 * ReqFore.row hd Q ε h p x w η H₀ e := by
  rw [residual,nodeRow_saturated,ReqFore.raise,ReqFore.row]
  rw [← mul_assoc,← mul_assoc,← Real.exp_add, mul_assoc]
  congr 2
  ring

theorem short_node (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η)
    (hc : c ∈ C₀) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hs : D4.short q.1) (hp : W₀ (f₀ I) ≠ 0) :
    residual hd ε h q.1 * D₀ False (I.recd,q) ≤
      shortPay hd ε h I.recd.base.term.span (ReqRole.clip q) := by
  refine (saturated hd Q ε h p x w η α G (I.recd,q)).le.trans ?_
  exact short_actual hd Q ε h p x w η v H₀ hr ht hw hη hc hI hq hs
    (partW_live hd Q ε h p x w η a v H₀ hp q hq).2

theorem short_atom (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η)
    (hc : c ∈ C₀) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hp : W₀ (f₀ I) ≠ 0)
    {b : ReqRole.Atom d x.t} (hb : b ∈ ReqRole.atoms (f₀ I))
    {z : D4.Inc d} (hz : b.row = some z) (hq' : b.row = some (ReqRole.clip q)) (hs : D4.short z.1) :
    residual hd ε h q.1 * D₀ False (I.recd,q) ≤ shortPay hd ε h b.span z := by
  have he : ReqRole.clip q = z := Option.some.inj (hq'.symm.trans hz)
  have hspan : b.span = I.recd.base.term.span := by
    rcases ReqRole.mem_atoms.mp hb with rfl | ⟨r,_,rfl⟩ <;> rfl
  rw [hspan,← he]
  rw [← he] at hs
  exact short_node hd Q ε h p x w η a v α G hr ht hw hη hc hI hq hs hp

/-- This applies on a fixed primary header as well as on the secondary
role where the header is absent. A chosen actual witness is only counted
through its atom. -/
theorem fixed_fibre (S : Finset (ReqRole.Atom d t)) (W : ReqRole.Atom d t → ℝ)
    (j B : ℕ) (z : D4.Inc d) (hdr : Option (ReqRole.Header d t))
    (hfixed : ∀ b ∈ S, b.mark = j ∧ b.span = B ∧ b.row = some z ∧ b.hdr = hdr)
    (hpay : ∀ b ∈ S, W b ≤ shortPay hd ε h B z) :
    ∑ b ∈ S, W b ≤ shortPay hd ε h B z := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨b,hb⟩
  · rw [sum_empty]
    exact shortPay_nn hd ε h B z
  have he {u : ReqRole.Atom d t} (hu : u ∈ S) : u = ⟨j,B,some z,hdr⟩ := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hfixed u hu
    cases u
    simp only at h₁ h₂ h₃ h₄
    simp [h₁,h₂,h₃,h₄]
  have ht : S = {b} := by
    ext u
    rw [mem_singleton]
    exact ⟨fun hu => (he hu).trans (he hb).symm,fun h => h.symm ▸ hb⟩
  have := hpay b hb
  rw [ht,sum_singleton]
  exact this


/-- Price the support window separately from the terminal fee included in the
non-wall historical estimate. -/
theorem residual_factor (q : D4.Inc d) :
    residual hd ε h q.1 =
      Real.exp (ν₀ + s₀ * ((2 + q.1.traj : ℕ) : ℝ)) *
      Real.exp (8 * σ₀ * (((slotCode q).2.1:ℝ) + 2)) := by
  rw [residual,← Real.exp_add,(short_indices hd ε h q).1]
  congr 1
  push_cast
  ring

/-- No witness for the original scalar tag or decorated name is needed
as part of the role.  The actual terminal gives one at the stated fee. -/
theorem short_project (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : SampleGood hd Q ε h p x η)
    (hc : c ∈ C₀) (hI : I ∈ c) (hp : W₀ (f₀ I) ≠ 0)
    {b : ReqRole.Atom d x.t} (hb : b ∈ ReqRole.atoms (f₀ I))
    {z : D4.Inc d} (hz : b.row = some z) (hs : D4.short z.1) :
    b.mark = I.recd.base.tmark ∧ b.span = I.recd.base.term.span ∧
    (z.1.term = .static ∨ z.1.term = .u2lo ∨ z.1.term = .u2hi (slotCode z).2.2 ∨
      (z.1.term = .z4 ∧ z.1.rho = (slotCode z).2.2)) ∧
    ∃ q ∈ ReqRole.back (f₀ I), ReqRole.clip q = z ∧
      residual hd ε h q.1 * D₀ False (I.recd,q) ≤ shortPay hd ε h b.span z := by
  obtain ⟨q,hq,hz'⟩ := ReqRole.row_of_atom hb hz
  have hm : q ∈ D4.rows I.recd := List.mem_of_mem_drop hq
  have hspan : b.span = I.recd.base.term.span := by
    rcases ReqRole.mem_atoms.mp hb with rfl | ⟨r,_,rfl⟩ <;> rfl
  refine ⟨ReqRole.mark_eq hb,hspan,?_,q,hq,hz',?_⟩
  · subst z
    exact short_cases hd Q ε h p x w hc hI hm hs
  · exact short_atom hd Q ε h p x w η a v α G hr ht hw hη hc hI hm hp hb hz
      (hz.trans (congrArg some hz'.symm)) hs

/-- The hypothesis on a fixed header in the primary history sum. -/
theorem primary_fibre (S : Finset (ReqRole.Atom d x.t)) (W : ReqRole.Atom d x.t → ℝ)
    (f : ReqRole.Atom d x.t → Part d x.t)
    (j B : ℕ) (z : D4.Inc d)
    (hfixed : ∀ b ∈ S, b.mark = j ∧ b.span = B ∧ b.row = some z ∧
      b.hdr = some (ReqRole.header (f₀ (f b))))
    (hpay : ∀ b ∈ S, W b ≤ shortPay hd ε h B z)
    (u : ReqRole.Header d x.t) :
    ∑ b ∈ S.filter (fun b => ReqRole.header (f₀ (f b)) = u), W b ≤ shortPay hd ε h B z := by
  apply fixed_fibre hd ε h _ W j B z (some u)
  · intro b hb
    obtain ⟨hm,he⟩ := mem_filter.mp hb
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hfixed b hm
    exact ⟨h₁,h₂,h₃,h₄.trans (congrArg some he)⟩
  · exact fun b hb => hpay b (mem_filter.mp hb).1

end ReqFine
end CritFPTAS.CA1V2J.P16.P16K3
end
