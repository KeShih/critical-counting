import CritFPTAS.CA1V2_P16K3_ReqRolePath
import CritFPTAS.CA1V2_P16K3_ReqRoleCost
import CritFPTAS.CA1V2_P16K3_ReqRoleOrbit

/-! Pay the branches of actual arrow components by one column inequality.
At a wall only the root remains. In the other two sums a marked orbit
remains, with the time mark taken on the local (non-target) support. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset Function ArrowForest AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX Principal.Mixed
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4096

variable {d m t : ℕ}

section Family
variable (G : Finset (Finset (Atom d t)))

def verts := G.biUnion id

def inbound (u v : Atom d t) : Prop :=
  (∃ q, u.row = some q ∧ D4.demand q.1 = true) ∧ sends u v ∧
    ∃ B ∈ G, u ∈ B ∧ v ∈ B

def Covers := ∀ B ∈ G, ∃ π : B → B, Follows π ∧
  ∀ v : B, v ∉ periodicPts π → inbound G v.val (π v).val

def ordinary := G.filter (fun B => ¬ wall B)

variable (w a : Atom d t → ℝ)

def incoming := ∀ y, ∑ x ∈ (verts G).filter (fun x => inbound G x y),
    w x * Real.exp (a x) ≤ a y

def tally (mark : Atom d t → Prop) (needPair : Prop) :=
  ∑ k ∈ range (verts G).card, ∑ r : Fin (k+1),
    ∑ u ∈ menu (verts G) mark (spine (ordinary G) needPair) k r,
      ∏ i, w (u i) * Real.exp (a (u i))

def walls := ∑ u ∈ verts G with u.row = none, w u * Real.exp (a u)

theorem sum_roots (hw : ∀ x, 0 ≤ w x) (hload : incoming G w a)
    (hcov : Covers G) (hwall : ∀ B ∈ G, wall B → ∃ z ∈ B, z.row = none) :
    (∑ B ∈ G with wall B, ∏ x ∈ B, w x) ≤ walls G w a := by
  let W := G.filter wall
  let D := (verts G).filter fun u => u.row = none
  let T (z : Atom d t) := W.filter (fun B => z ∈ B)
  have hD (B) (hB : B ∈ W) : B ⊆ verts G :=
    fun x hx => mem_biUnion.mpr ⟨B,(mem_filter.mp hB).1,hx⟩
  refine le_trans (b := ∑ z ∈ D, ∑ B ∈ T z, ∏ x ∈ B, w x) ?_ ?_
  · conv_rhs => simp only [T,sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun B hB => ?_
    obtain ⟨z,hz,ho⟩ := hwall B (mem_filter.mp hB).1 (mem_filter.mp hB).2
    have hz' : z ∈ D := mem_filter.mpr ⟨hD _ hB hz,ho⟩
    refine le_trans (b := if z ∈ B then ∏ x ∈ B, w x else 0) (by rw [if_pos hz])
      (single_le_sum (f := fun i => if i ∈ B then ∏ x ∈ B, w x else 0) ?_ hz')
    intro i _
    split
    · exact prod_nonneg fun x _ => hw x
    · exact le_rfl
  · refine sum_le_sum fun z hz => ?_
    obtain ⟨hz',hno⟩ := mem_filter.mp hz
    refine le_trans (sum_fibre (verts G) (inbound G) w a (T z) {z} (fun x _ => hw x)
      hload (singleton_subset_iff.mpr hz') ?_) (by rw [prod_singleton])
    intro B hB
    obtain ⟨hBW,hzB⟩ := mem_filter.mp hB
    obtain ⟨π,hπ,hr⟩ := hcov B (mem_filter.mp hBW).1
    let v : B := ⟨z,hzB⟩
    have he : π v = v := by
      by_contra hn
      obtain ⟨q,hq,_⟩ := hπ.edge v hn
      have hbad : (none : Option (D4.Inc d)) = some q := hno.symm.trans hq
      cases hbad
    have ho : Orbit π (0 : Fin (0+1)) (fun _ => v) :=
      ⟨fun i j _ => Fin.ext (by omega), fun _ => he, fun i =>
        iff_of_true (mk_mem_periodicPts (show 0 < 1 by decide) he) (Fin.zero_le i)⟩
    refine ⟨hD B hBW,singleton_subset_iff.mpr hzB,?_⟩
    simpa [v] using orbit_attached (inbound G) hπ.reaches ho hr

end Family

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  (A : Finset (CanonComp d x.t)) (ha : ∀ γ ∈ A, ReqSelf.goodSelf hd Q ε h p x w η γ)
local notation "L₀" => (plan hd Q ε h)
local notation "G₀" => (Cluster.blocks adj (Finset.image encode A))
local notation "f₀" => (f L₀)
local notation "g₀" => (g L₀)

include hx hw ha in
theorem block_data :
    Covers G₀ ∧
    (∀ B ∈ G₀, wall B → ∃ z ∈ B, z.row = none) ∧
    (∀ B ∈ G₀, B.biUnion f₀ = B.biUnion g₀) := by
  have aux (B : Finset (Atom d x.t)) (hB : B ∈ G₀) :
      ∃ γ ∈ A, Cluster.Closed adj (encode γ) B ∧ Cluster.Linked adj B := by
    obtain ⟨S,hS,hb⟩ := mem_biUnion.mp hB
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hS
    exact ⟨γ,hγ,(mem_filter.mp hb).2⟩
  refine ⟨?_,?_,?_⟩
  · intro B hB
    obtain ⟨γ,hγ,hb,hl⟩ := aux B hB
    obtain ⟨π,hπ⟩ := exists_follows hl (fun u v z hy hz =>
      Subtype.ext (receiver_unique hd Q ε h x w η hx hw (ha _ hγ)
        (hb.1 v.property) (hb.1 z.property) hy hz))
    refine ⟨π,hπ,fun z hz => ⟨?_,?_,B,hB,z.property,(π z).property⟩⟩
    · exact nonperiodic_scalar hd Q ε h p x w η hx hw (ha _ hγ) hb hπ.next hπ.edge z hz
    · exact hπ.edge z fun he => hz (mk_mem_periodicPts (show 0 < 1 by decide) he)
  · intro B hB
    obtain ⟨γ,hγ,hb,_⟩ := aux B hB
    exact (wall_block hd Q ε h p x w η hx hw (ha _ hγ) hb.1).mp
  · intro B hB
    obtain ⟨γ,hγ,hb,_⟩ := aux B hB
    exact closed_union hd Q ε h x w η hx hw (ha _ hγ) hb

variable (c v a : Atom d x.t → ℝ) (σ : ℝ)

include hx hw ha in
theorem branch_bounds (hc : ∀ u, 0 ≤ c u) (hv : ∀ u, 0 ≤ v u) (hs : 0 < σ)
    (hprice : ∀ u ∈ verts G₀, c u * Real.exp (2*σ) ^ (g₀ u).card ≤ v u)
    (hload : incoming G₀ v a) :
    (∀ i, Cluster.layer c f₀ G₀ (Real.exp σ) (fun B => ¬ wall B) i ≤
      tally G₀ v a (fun u => i ∈ g₀ u) False) ∧
    (∑ B ∈ G₀ with ¬ wall B ∧ pair B, Cluster.raised c f₀ (Real.exp σ) B) ≤
      tally G₀ v a (fun _ => True) True ∧
    (∑ B ∈ G₀ with wall B, Cluster.raised c f₀ (Real.exp (2*σ)) B) ≤ walls G₀ v a := by
  obtain ⟨hcov,hwall,hsites⟩ := block_data hd Q ε h p x w η hx hw A ha
  have hD (B) (hB : B ∈ G₀) : B ⊆ verts G₀ :=
    fun u hu => mem_biUnion.mpr ⟨B,hB,hu⟩
  have hD' (B) (hB : B ∈ ordinary G₀) : B ⊆ verts G₀ := hD B (mem_filter.mp hB).1
  have hcov' : ∀ B ∈ ordinary G₀, ∃ π : B → B, Follows π ∧
      ∀ u : B, u ∉ periodicPts π → inbound G₀ u.val (π u).val :=
    fun B hB => hcov B (mem_filter.mp hB).1
  have htilt (B) (hB : B ∈ G₀) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 2*σ) :
      Cluster.raised c f₀ (Real.exp r) B ≤ ∏ u ∈ B, v u := by
    refine le_trans (b := ∏ u ∈ B, c u * Real.exp (2*σ) ^ (g₀ u).card) ?_
      (prod_le_prod₀ (fun u _ => mul_nonneg (hc u) (pow_nonneg (Real.exp_pos _).le _))
        (fun u hu => hprice u (hD B hB hu)))
    rw [Cluster.raised,hsites B hB,prod_mul_distrib,prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (Real.one_le_exp_iff.mpr hr) (card_biUnion_le ..)).trans
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hr') _))
      (Cluster.wt_nonneg c hc B)
  have hσ : σ ≤ 2*σ := by linarith
  refine ⟨?_,?_,?_⟩
  · intro i
    refine le_trans ?_ (sum_sites (ordinary G₀) (verts G₀) (inbound G₀) v a
      (fun u => i ∈ g₀ u) (fun u _ => hv u) hload hD' hcov')
    generalize hp : (fun B : Finset (Atom d x.t) => ¬wall B) = P
    unfold Cluster.layer
    refine le_trans (sum_le_sum (g := fun B => ∏ x ∈ B, v x)
      (fun B hB => htilt B (mem_filter.mp hB).1 σ hs.le hσ)) ?_
    refine le_of_eq (sum_congr ?_ (fun _ _ => rfl))
    ext B
    by_cases hB : B ∈ G₀
    · simp only [ordinary,mem_filter,hB,true_and,← hp]
      rw [hsites B hB,mem_biUnion]
    · simp [ordinary,hB]
  · refine le_trans ?_ (sum_pairs (ordinary G₀) (verts G₀) (inbound G₀) v a
      (fun u _ => hv u) hload hD' hcov')
    rw [ordinary,filter_filter]
    exact sum_le_sum fun B hB => htilt B (mem_filter.mp hB).1 σ hs.le hσ
  · refine le_trans ?_ (sum_roots G₀ v a hv hload hcov hwall)
    exact sum_le_sum fun B hB => htilt B (mem_filter.mp hB).1 (2*σ) (by positivity) le_rfl

include hx hw ha in
theorem grouped_orbits (X Y b : ℝ) (hc : ∀ u, 0 ≤ c u) (hv : ∀ u, 0 ≤ v u) (hs : 0 < σ)
    (hprice : ∀ u ∈ verts G₀, c u * Real.exp (2*σ) ^ (g₀ u).card ≤ v u)
    (hload : incoming G₀ v a)
    (hsite : (∑ i, tally G₀ v a (fun u => i ∈ g₀ u) False ^ 2) ≤ X)
    (hwall : walls G₀ v a ≤ Y)
    (hcost : let t := Real.exp σ - 1
      (4 + 2*t^2) * (X / t^2 + Y / σ / t) + Y ≤ b / 64)
    (hpair : tally G₀ v a (fun _ => True) True ≤ b / 8)
    (hX : X ≤ b / 2) :
    ∃ K : Fin (x.t+1) → ℝ, (∀ i, 0 ≤ K i) ∧
      (∑ i, K i) + (∑ γ ∈ A with ¬ solo γ, Chosen.discount L₀ K (cost c) γ) ≤ b / 64 ∧
      (∑ γ ∈ A.filter solo with Trim.main γ ∧ compSingles x w γ = ∅, (cost c) γ) ≤ b / 8 ∧
      (∑ i, (∑ γ ∈ A.filter solo with i ∈ Chosen.time L₀ γ, (cost c) γ) ^ 2) ≤ b / 2 := by
  obtain ⟨hsites,hpairs,hwalls⟩ :=
    branch_bounds hd Q ε h p x w η hx hw A ha c v a σ hc hv hs hprice hload
  refine grouped_cost hd Q ε h p x w η hx hw A ha c hc σ X Y b hs ?_
    (hwalls.trans hwall) hcost (hpairs.trans hpair) hX
  refine le_trans (sum_le_sum fun i _ => ?_) hsite
  exact pow_le_pow_left₀
    (Cluster.layer_nn c f₀ G₀ _ hc (Real.one_le_exp_iff.mpr hs.le) _ i) (hsites i) _

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
