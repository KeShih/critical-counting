import CritFPTAS.CA1V2_P16K3_MatEnergy
import CritFPTAS.CA1V2_P16K3_Arms
import CritFPTAS.CA1V2_P16K3_TermRows

/-!
# Static and low matrix rows on D4.atSlot

The geometric length of a nonzero row is witnessed by a common prefix
of the two actual projected arms. If the row has only one leg, the second
arm is the same leg. The pivot edge is counted once in either case.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.MatJoint
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD SC.Proj
open P16 altAgy altAgy.ShiftedN15 altAgyR2 SCStops Terminal P7K.S1
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1400

variable {d m : ℕ}

private lemma qry_low {L : Plan d} {x : Instc d} {w : Word d x.t}
    {wd j : ℕ} {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (hq : q ∈ D4.atSlot L x w wd j name s)
    (hm : q.1.ch = .mat) (ht : q.1.term = .u2lo) :
    q.1.qry = D4.lowRange L q.1 := by
  obtain ⟨ℓ,hℓ,t,htr,rfl⟩ := mem_atSlot hq
  obtain ⟨v,hv,htv⟩ := List.mem_flatMap.mp htr
  have hch : v.ch = .mat := ((er_fields (er_of_mem_terms htv)).2.1).symm.trans hm
  have hst : v.term = .static := by
    obtain ⟨a,rfl,_⟩ := mem_alternatives hv
    exact (label_props hℓ).1
  change t.term = .u2lo at ht
  change t.qry = D4.lowRange L t
  rcases List.mem_cons.mp htv with rfl|hc
  · exact (show CTerm.static ≠ .u2lo by decide) (hst.symm.trans ht) |>.elim
  rcases List.mem_append.mp hc with hc|hc
  · simp only [hch] at hc
    rcases List.mem_cons.mp hc with rfl|hc
    · rfl
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
      cases ht
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
    cases ht

/-- The two-arm length includes their shared initial edge. -/
def Fork (r : RowD) (l : ℕ) : Prop :=
  ∃ a, 1 ≤ a ∧ a ≤ (D4.mainLeg r).length - 1 ∧ a ≤ (D4.testLeg r).length - 1 ∧
    (D4.mainLeg r).take (a+1) = (D4.testLeg r).take (a+1) ∧
    l = ((D4.mainLeg r).length-1) + ((D4.testLeg r).length-1) - a

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "D" => (D6.observed x L₀ p η)
local notation "α₀" => (auxSrc hd Q ε h x w (D6.Draw.status D))
set_option quotPrecheck false in
local notation "X₀" => (shSys hd Q ε h x (D0.layout hd ε).Dc (x.t + 2 * Fintype.card x.V + 4) w (D6.Draw.status D))
variable {wd j : ℕ} {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}

theorem fork (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hq : q ∈ D4.atSlot L₀ x w wd j name s) (hm : q.1.ch = .mat)
    (I : IRec2 d) (i : D6.Index d x.t) (n : ℕ) (z : Pos (d-1))
    (hn : unitAtDepth L₀ p x w η I q.1 i n none ≠ 0)
    (hz : z ∈ nodes (D8.T0D (D8.slot x w i n)))
    (ha : D8.arm x (D8.slot x w i n) z = some (D4.mainLeg q.1)) :
    let l := (rowShortLabel hd Q ε h p x (D8.slot x w i n) q.1 z).m0 + 1
    q.1.traj ≤ l ∧ Fork q.1 l := by
  obtain ⟨hs,he,_⟩ := Geo.atSlot_shape x w hq
  have hshape : Geo.LegShape x w q.1.pos s q.1 := by rw [he]; exact hs
  have hp := remote hd Q ε h p x w η I q.1 i n ht hw hm hshape hn z hz ha
  obtain ⟨ht',hl,_⟩ := Arms.atSlot x w L₀ wd j name s hq
  exact ⟨Arms.joint_le hd Q ε h p x (D8.slot x w i n) q.1 z ha ht' hl hm hp,
    Arms.joint_prefix hd Q ε h p x (D8.slot x w i n) q.1 z ha fun b hb => ⟨hm,hp b hb⟩⟩

theorem static_paid (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (hq : q ∈ D4.atSlot L₀ x w wd j name s) (hm : q.1.ch = .mat) (hs : q.1.term = .static)
    (I : IRec2 d) (i : D6.Index d x.t) (hn : unitBefore L₀ p x w η I q.1 i ≠ 0) :
    ∃ l, q.1.traj ≤ l ∧ Fork q.1 l ∧
      ‖unitBefore L₀ p x w η I q.1 i‖ * Real.exp (charge hd ε h q.1) ≤
        paid hd ε h l ((q.1.alt.map Prod.fst).getD 0) := by
  obtain ⟨n,z,hz,ha,he,hb⟩ := static_weight hd Q ε h p x w η I q.1 i ht hw hη q.2
    (.inr (.inr hm)) hs hn
  rw [he] at hn
  obtain ⟨hl,hf⟩ := fork hd Q ε h p x w η ht hw hq hm I i n z hn hz ha
  refine ⟨_,hl,hf,le_trans ?_ (pay hd ε h Q q.1 _ (.inl hs) hl)⟩
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine hb.trans (le_mul_of_one_le_right (weight_nonneg hd ε h _ _) ?_)
  exact Real.one_le_exp (mul_nonneg (D0.beta_pos hd h).le (Nat.cast_nonneg _))

theorem low_paid (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (hq : q ∈ D4.atSlot L₀ x w wd j name s) (hm : q.1.ch = .mat) (hs : q.1.term = .u2lo)
    (I : IRec2 d) (i : (α₀).ι) {s' : Fin d} (ha : D6.physical x w i.1 = some (j,s'))
    (hn : unitBefore L₀ p x w η I q.1 i.1 ≠ 0) :
    ∃ l, q.1.traj ≤ l ∧ Fork q.1 l ∧
      ‖unitBefore L₀ p x w η I q.1 i.1‖ * Real.exp (charge hd ε h q.1) ≤
        paid hd ε h l ((q.1.alt.map Prod.fst).getD 0) *
          (X₀).dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i := by
  obtain ⟨hpos,_,hsz⟩ := atSlot_caps L₀ x w wd j name s hq
  obtain ⟨n,z,hz,ha',hne,hb⟩ := low_weight hd Q ε h p x w η ht hw hη I q.1
    (.inr (.inr hm)) hs q.2 i (j,s') ha hpos hsz hn
  obtain ⟨hl,hf⟩ := fork hd Q ε h p x w η ht hw hq hm I i.1 n z hne hz ha'
  refine ⟨_,hl,hf,(mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_⟩
  rw [mul_right_comm]
  have hdlo : 0 ≤ (X₀).dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (pay hd ε h Q q.1 _ (.inr ⟨hs,qry_low hq hm hs⟩) hl) hdlo


section Fixed

/-- Number of shared edges in the longest common projected prefix. -/
def common (r : RowD) : ℕ :=
  Nat.findGreatest (fun a => (D4.mainLeg r).take (a+1) = (D4.testLeg r).take (a+1))
    (min ((D4.mainLeg r).length - 1) ((D4.testLeg r).length - 1))

/-- The deterministic length used after the degree and support charges. -/
def length (r : RowD) : ℕ :=
  ((D4.mainLeg r).length - 1) + ((D4.testLeg r).length - 1) - common r

theorem length_le {r : RowD} {l : ℕ} (hf : Fork r l) :
    length r ≤ l ∧ Fork r (length r) := by
  obtain ⟨a,h1,ha,hb,he,rfl⟩ := hf
  have hmax : a ≤ common r := Nat.le_findGreatest (le_min ha hb) he
  have hc : common r ≤ min ((D4.mainLeg r).length - 1) ((D4.testLeg r).length - 1) :=
    Nat.findGreatest_le _
  exact ⟨Nat.sub_le_sub_left hmax _, common r,h1.trans hmax,
    (le_min_iff.mp hc).1,(le_min_iff.mp hc).2,
    Nat.findGreatest_spec (P := fun b =>
      (D4.mainLeg r).take (b+1) = (D4.testLeg r).take (b+1)) (le_min ha hb) he,rfl⟩

theorem paid_antitone (k : ℕ) : Antitone (fun l => paid hd ε h l k) := by
  intro a b hab
  have hb := beta_le_tiny_log hd ε h
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hr : 0 ≤ Real.log d - 19 * D0.beta hd ε := by linarith only [hb,hl]
  have ht : 0 ≤ total hd ε h :=
    mul_nonneg (mul_nonneg (price_nonneg hd ε h) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  dsimp only [paid,dpow]
  rw [show d - 1 + 1 = d by omega, Real.rpow_def_of_pos hd0, Real.rpow_def_of_pos hd0,
    mul_assoc (total hd ε h), mul_assoc (total hd ε h), ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ ht
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hab) hr]

def fixed (r : RowD) : ℝ := paid hd ε h (length r) ((r.alt.map Prod.fst).getD 0)

theorem static_fixed (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (hq : q ∈ D4.atSlot L₀ x w wd j name s) (hm : q.1.ch = .mat) (hs : q.1.term = .static)
    (I : IRec2 d) (i : D6.Index d x.t) :
    ‖unitBefore L₀ p x w η I q.1 i‖ * Real.exp (charge hd ε h q.1) ≤ fixed hd ε h q.1 := by
  by_cases hn : unitBefore L₀ p x w η I q.1 i = 0
  · rw [hn,norm_zero,zero_mul]
    exact paid_nonneg hd ε h _ _
  obtain ⟨l,_,hf,hb⟩ := static_paid hd Q ε h p x w η ht hw hη hq hm hs I i hn
  exact hb.trans (paid_antitone hd ε h _ (length_le hf).1)

theorem low_fixed (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (hq : q ∈ D4.atSlot L₀ x w wd j name s) (hm : q.1.ch = .mat) (hs : q.1.term = .u2lo)
    (I : IRec2 d) (i : (α₀).ι) {s' : Fin d} (ha : D6.physical x w i.1 = some (j,s')) :
    ‖unitBefore L₀ p x w η I q.1 i.1‖ * Real.exp (charge hd ε h q.1) ≤ fixed hd ε h q.1 *
      (X₀).dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i := by
  have hdlo : 0 ≤ (X₀).dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  by_cases hn : unitBefore L₀ p x w η I q.1 i.1 = 0
  · rw [hn,norm_zero,zero_mul]
    exact mul_nonneg (paid_nonneg hd ε h _ _) hdlo
  obtain ⟨l,_,hf,hb⟩ := low_paid hd Q ε h p x w η ht hw hη hq hm hs I i ha hn
  exact hb.trans (mul_le_mul_of_nonneg_right (paid_antitone hd ε h _ (length_le hf).1) hdlo)

end Fixed

end CritFPTAS.CA1V2J.P16.P16K3.MatJoint
end
