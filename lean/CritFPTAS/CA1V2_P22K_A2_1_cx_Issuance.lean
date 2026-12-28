import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Price

/-!
# P22K A2.1 for an explicit descriptor spelling

Only the strings in the descriptor entries of the contour vary. The
trials, reports, tickets, clock and hidden sample are the ones in D10
and D11. The proof of the hit uses the grade in the tail of the frame,
so it also applies to an overlong frame. See packets.md:37,44,94–102.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX.Spell
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
open private Trace.frame_bound from CritFPTAS.CA1V2_P22_Count

set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {Q : Quadrature d m} {w : Word d x.t} {ρ : Fin x.t → Fin m}
  {u : Trace.Base L p x} {r : D11.Record L p x} {s : Code d}
  {f : D11.Probe x.V → D5.Bits}

def Valid (w : Word d x.t) (u : Trace.Base L p x) (r : D11.Record L p x) (s : Code d) :=
  D11.canonical s ∧ D11.pieces s = [s] ∧
    ∀ (hn : clock L p x w r ≤ x.t) (b : Trial), trialKind b = .rcd →
      D11.hit L p x u.fixed (Reports.snap x w (clock L p x w r) hn s) b s = true

def Complete (sp : Rule) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (r : D11.Record (plan hd Q ε h) p x),
      r ∈ D11.records (plan hd Q ε h) p x w → Retained (plan hd Q ε h) p x r →
      AH.setE1 (piece Q (plan hd Q ε h) p x w ρ r.parts u.fixed) ≠ 0 →
      ∃ s, encode w r (sp (plan hd Q ε h) p x) = some s ∧
        s.length ≤ cutL p.CQ x.n x.s ∧ Valid w u r s

theorem complete_frozen : Complete D11.spelling ↔ A2_1 := Iff.rfl

theorem asks (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hr : r ∈ D11.records L p x w) (hs : encode w r f = some s) :
    D10.asks x (center w r) s = need w r := by
  have hu := (Contour.issuer_mem x w hw _ (Contour.required_sub p x L w _ _)
    (Contour.record_nonempty p x L w hg hw r hr)).2
  exact (Contour.frame_asks p x _ hd hs).trans (insert_eq_of_mem hu)

private theorem form (hd : 2 ≤ d) (hs : encode w r f = some s) :
    s ≠ [] ∧ Fin.last (d+1) ∉ s := by
  unfold encode at hs
  obtain ⟨b,hb,_,rfl⟩ := Contour.frame_header p x _ hs
  unfold D11.planWalk at hb
  exact ⟨S1.contour_ne_nil x _ _ _, S1.contour_sep x (by omega) _ _ _
    (of_decide_eq_true (List.mem_filter.mp (List.argmin_mem hb)).2).1⟩

private theorem grade (hd : 2 ≤ d) (hs : encode w r f = some s) :
    budget r ≤ L.stepRadius * s.length := by
  refine Nat.mul_le_mul_left _ (max_le (List.length_pos_of_ne_nil (form hd hs).1) ?_)
  unfold encode at hs
  have h := Trace.frame_bound p x _ _ _ _ _ _ _ hs
  simp only [Dictionary.tailOf,List.length_append,D5.fields,List.flatMap_cons,
    D5.tally,List.length_replicate,List.length_cons] at h
  omega

/-- The code can be changed after choosing the physical ticket. -/
theorem valid (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hr : r ∈ D11.records L p x w) (hs : encode w r f = some s)
    (ht : Certificate L p x w (D10.observe L p x u.fixed) (need w r) (budget r)) :
    Valid w u r s := by
  classical
  obtain ⟨hne,hsep⟩ := form hd hs
  refine ⟨S1.canonical_single hne hsep,S1.pieces_single hsep,?_⟩
  intro hn b hb
  let n := clock L p x w r
  let g := S1.issueView x w n s b
  have ha : D10.asks x (D6.vertex x w n) s = need w r := asks hd hg hw hr hs
  have hf (i : ℕ) (hi : i ≤ x.t) (hz : D6.vertex x w i ∈ need w r) :
      D10.fact x w i ∈ g.seen := by
    have hi' : i ≤ n := by
      have h := le_sup (f := D11.atSite x w) hz
      rwa [show D11.atSite x w (D6.vertex x w i) = i from
        atSite_vertex x w hw ⟨i,Nat.lt_succ_of_le hi⟩] at h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi')),
      by change D6.vertex x w i ∈ D10.asks x (D6.vertex x w n) s; rwa [ha]⟩
  have he : D10.required x g = need w r := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,hm,rfl⟩ := mem_image.mp hz
      rw [← ha]
      exact (mem_filter.mp hm).2
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (Contour.required_sub p x L w _ _ hz)
      exact mem_image.mpr ⟨_,hf i (Nat.le_of_lt_succ (mem_range.mp hi)) hz,rfl⟩
  apply (S1.hit_iff hw u.fixed n hn b hne hsep).mpr
  refine common_test (S1.issue_extends x w (x.P.sdl_bareLive_of_live w hw) n s b)
    hb he (grade hd hs) ?_ ht
  intro v hv i hi hz
  obtain ⟨j,hj,hj'⟩ := mem_image.mp (hv.2.2 (hf i hi hz))
  exact ⟨j,(Nat.le_of_lt_succ (mem_range.mp hj)).trans hn,hj'.symm⟩

section
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

/-- The empty descriptor payload already pays for the geometric witness.
No rank or upper bound on the final frame is needed. -/
theorem ticket (hc : WalkBound) (htr : Trigger (fun _ => True))
    (hx : OK (L₀).K ε p x) (hw : x.P.live w) (ρ : Fin x.t → Fin m)
    (u : Trace.Base L₀ p x) (r : D11.Record L₀ p x) (hr : r ∈ D11.records L₀ p x w)
    (hk : Retained L₀ p x r) (hn : AH.setE1 (piece Q L₀ p x w ρ r.parts u.fixed) ≠ 0) :
    Certificate L₀ p x w (D10.observe L₀ p x u.fixed) (need w r) (budget r) := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hp : price r ≤ cutL p.CQ x.n x.s :=
    (Nat.mul_le_mul_left (L₀).charge hk).trans (fits_depth hd Q ε h p x hx)
  obtain ⟨e,he,hl⟩ := erasure hx.1 hg hw hr (hc hd Q ε h p x hx w hw ρ u r hr hk hn) hp
  have hb : budget r ≤ D10.limit L₀ p x :=
    (grade hd he).trans (Nat.mul_le_mul_left _ (show e.length ≤ cutL p.CQ x.n x.s by omega))
  by_cases ho : Obstacle w r
  · have hstep : 2 ≤ (L₀).stepRadius := by
      change 2 ≤ D0.radius hd ε
      unfold D0.radius
      exact (Nat.le_mul_of_pos_right 2 (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have htwo : 2 ≤ budget r := hstep.trans (Nat.le_mul_of_pos_right _ (le_max_left 1 _))
    exact permanent hw (htwo.trans hb) htwo ho
  obtain ⟨I,hI,q,hq,hactive⟩ := active hx.1 hg hw hr ho
  obtain ⟨z,hz⟩ := row_value hI hq hn
  cases hi : D6.index x I.recd q with
  | none => simp [D8.row,hi] at hz
  | some i =>
    obtain ⟨J,hJ,t,ht,j,hj,hwit⟩ := htr hd Q ε h p x hx w ρ u r I q i
      ⟨hw,hr,hk,hn,ho,hb,hI,hq,hactive,hi,z,hz⟩ trivial
    exact witness_pay hx.1 hg hw hr hb hJ ht hj hwit

end

theorem complete_iff (hc : WalkBound) (htr : Trigger (fun _ => True)) (sp : Rule) :
    Complete sp ↔ Budget sp := by
  constructor
  · intro hi
    apply budget_of_sized
    intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
    obtain ⟨s,hs,hl,_⟩ := hi hd Q ε h p x hx w hw ρ u r hr hk hn
    exact ⟨s,hs,hl⟩
  intro hp d m hd Q ε h p x hx w hw ρ u r hr hk hn
  obtain ⟨s,hs,hl⟩ := sized_of_budget hc hp hd Q ε h p x hx w hw ρ u r hr hk hn
  exact ⟨s,hs,hl,valid hd (S1.plan_g hd Q ε h) hw hr hs
    (ticket hd Q ε h hc htr hx hw ρ u r hr hk hn)⟩

end CritFPTAS.CA1V2J.P22.K.A2.CX.Spell
end
