import CritFPTAS.CA1V2_P22_alt_kimi_B1

/-!
# CA-1 v2, P22 alternate descriptor-rank bounds

Every probe in the private dictionary comes from an actual claim. Its bad
set lies in the graph ball of the same radius, giving a sharp exponential
bound on the binary global-rank spelling.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.altKimi

open Finset AH AH.N ReadoutAsm CA2 SC.Phi P22 P22.Trace
open D10 (Trial Code)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}

private theorem firstClaim_bad_sub (w : Word d x.t) (i r : ℕ) (U : Finset x.V)
    (hU : U ⊆ x.P.gsBall r (D6.vertex x w i)) :
    (D11.firstClaim x w i r U).test.bad ⊆
      x.P.gsBall (D11.firstClaim x w i r U).test.radius
        (D11.firstClaim x w i r U).test.center := by
  exact (filter_subset _ _).trans hU

private theorem capClaims_bad_sub (w : Word d x.t) (i h : ℕ) (c : D11.Claim x.V)
    (hc : c ∈ D11.capClaims x w i h) :
    c.test.bad ⊆ x.P.gsBall c.test.radius c.test.center := by
  unfold D11.capClaims at hc
  dsimp only at hc
  let u := D6.vertex x w i
  let near := D11.sites x w (D11.band x.t i h)
  let radii := List.range' 1 h
  let remote := fun r => x.P.gsBall r u \ near
  have hremote (r : ℕ) : remote r ⊆ x.P.gsBall r u := sdiff_subset
  have hfirst (r : ℕ) (hr : r ≤ h) :
      (D11.firstClaim x w i h (remote r)).test.bad ⊆ x.P.gsBall h u :=
    (filter_subset _ _).trans ((hremote r).trans (x.P.gsBall_mono hr u))
  have hearly (r : ℕ) (hr : r ≤ h) :
      (⟨i,⟨u,h,false,remote r⟩,∅⟩ : D11.Claim x.V).test.bad ⊆ x.P.gsBall h u :=
    (hremote r).trans (x.P.gsBall_mono hr u)
  rcases List.mem_append.mp hc with hfull | hpast
  · split at hfull
    · rename_i he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hfull
      subst c
      simpa only [remote,near,u,D11.firstClaim] using hfirst h le_rfl
    · rename_i r he
      have hrmem : r ∈ radii := List.mem_of_find?_eq_some he
      have hrle : r ≤ h := by
        have hr' := List.mem_range'.mp hrmem
        omega
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hfull
      rcases hfull with rfl | rfl
      · simpa only [remote,near,u,D11.firstClaim] using hfirst (r - 1) (Nat.le_trans (Nat.sub_le _ _) hrle)
      · simpa only [remote,near,u,D11.firstClaim] using hfirst r hrle
  · split at hpast
    · rename_i he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hpast
      subst c
      simpa only [remote,near,u] using hearly h le_rfl
    · rename_i r he
      have hrmem : r ∈ radii := List.mem_of_find?_eq_some he
      have hrle : r ≤ h := by
        have hr' := List.mem_range'.mp hrmem
        omega
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hpast
      rcases hpast with rfl | rfl
      · simpa only [remote,near,u] using hearly (r - 1) (Nat.le_trans (Nat.sub_le _ _) hrle)
      · simpa only [remote,near,u] using hearly r hrle

private theorem changeClaims_bad_sub (w : Word d x.t) (I : IRec2 d) (q : D4.Inc d)
    (c : D11.Claim x.V) (hc : c ∈ D11.changeClaims L x w I q) :
    c.test.bad ⊆ x.P.gsBall c.test.radius c.test.center := by
  classical
  unfold D11.changeClaims at hc
  split at hc
  · rename_i hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    exact firstClaim_bad_sub w _ _ _ (filter_subset _ _)
  · contradiction

private theorem rowClaims_bad_sub (w : Word d x.t) (I : IRec2 d) (q : D4.Inc d)
    (c : D11.Claim x.V) (hc : c ∈ D11.rowClaims L x w I q) :
    c.test.bad ⊆ x.P.gsBall c.test.radius c.test.center := by
  unfold D11.rowClaims at hc
  dsimp only at hc
  split at hc
  · exact changeClaims_bad_sub w I q c hc
  · rcases List.mem_append.mp hc with h | h
    · exact capClaims_bad_sub w _ _ c h
    · exact changeClaims_bad_sub w I q c h

/-- Bad sets of all claims used by a record are supported in their own ball. -/
theorem claim_bad_sub (w : Word d x.t) (c : D11.Parts x) (F : D11.Signs L p x)
    (a : D11.Claim x.V) (ha : a ∈ D11.claims L p x w c F) :
    a.test.bad ⊆ x.P.gsBall a.test.radius a.test.center := by
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact sdiff_subset
  · obtain ⟨I,hI,h⟩ := List.mem_flatMap.mp h
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
    exact rowClaims_bad_sub w I.recd q a h

/-- Dictionary probes are claims of a live record, with nonempty bad set. -/
theorem probe_spec (a : D11.Probe x.V) (ha : a ∈ D11.probes L p x) :
    ∃ (w : Word d x.t) (r : D11.Record L p x) (c : D11.Claim x.V),
      x.P.live w ∧ r ∈ D11.records L p x w ∧ c ∈ D11.claims L p x w r.parts r.neg ∧
      c.test = a ∧ a.bad.Nonempty := by
  classical
  have ha' := (mem_filter.mp ha).1
  obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ha')
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c,hc,he⟩ := List.mem_map.mp h
  refine ⟨w,r,c,(mem_filter.mp (mem_toList.mp hw)).2,hr,hc,he,(mem_filter.mp ha).2⟩

/-- The global rank of a probe is bounded by the subsets of its own ball. -/
theorem probeGroup_card_le (a : D11.Probe x.V) :
    ((D11.probes L p x).filter fun b =>
      b.center = a.center ∧ b.radius = a.radius ∧ b.full = a.full).card ≤
        2 ^ (x.P.gsBall a.radius a.center).card := by
  let G := (D11.probes L p x).filter fun b =>
    b.center = a.center ∧ b.radius = a.radius ∧ b.full = a.full
  calc
    G.card ≤ (x.P.gsBall a.radius a.center).powerset.card := by
      apply card_le_card_of_injOn D11.Probe.bad
      · intro b hb
        apply mem_powerset.mpr
        obtain ⟨w,r,c,hw,hr,hc,hct,hbad⟩ := probe_spec b (mem_filter.mp hb).1
        have hs := claim_bad_sub w r.parts r.neg c hc
        have hg := (mem_filter.mp hb).2
        rw [← hct] at hg ⊢
        simpa [hg.1,hg.2.1] using hs
      · intro b hb c hc he
        have hgb := (mem_filter.mp hb).2
        have hgc := (mem_filter.mp hc).2
        cases b
        cases c
        obtain ⟨hcb,hrb,hfb⟩ := hgb
        obtain ⟨hcc,hrc,hfc⟩ := hgc
        simp only [D11.Probe.mk.injEq]
        exact ⟨hcb.trans hcc.symm,hrb.trans hrc.symm,hfb.trans hfc.symm,he⟩
    _ = 2 ^ (x.P.gsBall a.radius a.center).card := card_powerset _

/-- Exact exponential-in-radius estimate for the global descriptor rank. -/
theorem spelling_length_le_ball (a : D11.Probe x.V) :
    (D11.spelling L p x a).length ≤ a.radius + (d+2) ^ a.radius + 3 := by
  let rank := D11.testRank L p x (D11.testGroup L p x a) a
  have hcard : rank ≤ 2 ^ (x.P.gsBall a.radius a.center).card :=
    (D11.testRank_le_card L p x _ a).trans (probeGroup_card_le a)
  have hpow : 2 ^ (x.P.gsBall a.radius a.center).card ≤ 2 ^ ((d+2) ^ a.radius) :=
    Nat.pow_le_pow_right (by decide) (x.P.gsBall_card_le _ _)
  have hnext : 2 ^ ((d+2) ^ a.radius) < 2 ^ ((d+2) ^ a.radius + 1) := by
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hr : rank < 2 ^ ((d+2) ^ a.radius + 1) :=
    lt_of_le_of_lt (hcard.trans hpow) hnext
  have hd : (Nat.digits 2 rank).length ≤ (d+2) ^ a.radius + 1 :=
    (Nat.digits_length_le_iff (by decide) rank).mpr hr
  rw [spelling_length]
  change a.radius + (Nat.digits 2 rank).length + 2 ≤ _
  omega

private theorem sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show 2 ^ (n + 1) = 2 ^ n * 2 from pow_succ _ _]
    have hs : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
    nlinarith

/-- No fixed linear charge can dominate the generic ball-rank estimate when
its radius is allowed to grow linearly with that charge. -/
theorem exists_linear_charge_lt_generic_rank (hd : 2 ≤ d) (R C : ℕ) (hR : 1 ≤ R) :
    ∃ q : ℕ, 1 ≤ q ∧ C * q < (d + 2) ^ (R * q) := by
  refine ⟨C + 4, by omega, ?_⟩
  have hq : (C + 4) ^ 2 ≤ 2 ^ (C + 4) := sq_le_two_pow _ (by omega)
  have hp : 2 ^ (C + 4) ≤ (d + 2) ^ (R * (C + 4)) := calc
    2 ^ (C + 4) ≤ 2 ^ (R * (C + 4)) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hR)
    _ ≤ (d + 2) ^ (R * (C + 4)) := Nat.pow_le_pow_left (by omega) _
  have hc : C * (C + 4) < (C + 4) ^ 2 := by nlinarith
  omega

/-- Auxiliary contour estimate with the descriptor rank paid by its radius. -/
theorem auxCode_length_le_ball (g : D11.Context x) (mode : D11.Mode)
    (a : D11.Probe x.V) (start : x.V) (seg : List x.V) (s : Code d)
    (hc : D11.auxCode L p x g mode a start seg = some s) (n R : ℕ)
    (hw : ∃ z, D11.planWalk p x g.site
      (insert g.site seg.toFinset ∪ ({start} : Finset x.V) ∪
        (([(a.center,D10.Kind.descriptor,D11.spelling L p x a)] : D11.Names x).map
          Prod.fst).toFinset) = some z ∧ z.length ≤ n)
    (hr : a.radius ≤ R) :
    s.length ≤ n + 4 * ((n+1) * (7 + 2*(R+(d+2)^R+3)) + 1) + 8 := by
  apply auxCode_length_le g mode a start seg s hc n (R+(d+2)^R+3) hw
  have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ d+2) hr
  have hb := spelling_length_le_ball (L := L) (p := p) (x := x) a
  omega

#print axioms claim_bad_sub
#print axioms probe_spec
#print axioms probeGroup_card_le
#print axioms spelling_length_le_ball
#print axioms exists_linear_charge_lt_generic_rank
#print axioms auxCode_length_le_ball

end CritFPTAS.CA1V2J.altKimi
end
