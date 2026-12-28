import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Clusters
import CritFPTAS.CA1V2_P16K3_Norm_cx_Gas
import CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp
import CritFPTAS.CA1V2_P16_alt_agy_W2_Cut
import CritFPTAS.CA1V2_P7K_S1_Valid

/-!
# Collision of two arrow components

A joined family that is disconnected for R contains two different R-components
meeting at a site. Charge the first component, then one component containing
the contact, and sum the rest by Cluster.attached_sum. For sites covered at
most twice the estimate only uses a square sum of the single-component loads.
The estimate is finite and independent of the size of the ambient type α.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Cluster
open Finset Classical

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
  (w : α → ℝ) (f : α → Finset ι) (R : α → α → Prop) (G : Finset (Finset α)) (q : ℝ)

def load (i : ι) : ℝ :=
  ∑ B ∈ (blocks R G).filter (fun B => i ∈ B.biUnion f), raised w f q B

lemma load_nonneg (hw : ∀ u, 0 ≤ w u) (hq : 0 ≤ q) (i : ι) :
    0 ≤ load w f R G q i :=
  sum_nonneg fun B _ => mul_nonneg (wt_nonneg w hw B) (pow_nonneg hq _)

/-- Nonempty attached collections pay one local load at a point of attachment. -/
theorem nonempty_attached_sum (hsym : ∀ u v, R u v → R v u) (hw : ∀ u, 0 ≤ w u)
    (hq : 1 ≤ q) (hload : AtSites w f R G q)
    (n : ℕ) (A : Finset ι) (H : Finset (Finset α))
    (hH : ∀ U ∈ H, Remnant R G U ∧ U.card ≤ n ∧ Attached f A U ∧ U.Nonempty) :
    ∑ U ∈ H, wt w U ≤ q ^ A.card * ∑ i ∈ A, load w f R G q i := by
  have hhit : ∀ U ∈ H, ∃ i ∈ A, i ∈ U.biUnion f := by
    intro U hU
    obtain ⟨_,_,ha,hn⟩ := hH U hU
    obtain ⟨i,hi,hi'⟩ := ha U Subset.rfl hn
    exact ⟨i,hi'.resolve_right (by simp),hi⟩
  refine (altAgy.sum_le_sum_filter_of_exists H A (fun i U => i ∈ U.biUnion f) (wt w)
    (wt_nonneg w hw) hhit).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  let H₁ := H.filter (fun U => i ∈ U.biUnion f)
  let K := (blocks R G).filter (fun B => i ∈ B.biUnion f)
  have hpick : ∀ U ∈ H₁, ∃ B ∈ K, Closed R U B := by
    intro U hU
    obtain ⟨hU,hi⟩ := mem_filter.mp hU
    obtain ⟨u,hu,hui⟩ := mem_biUnion.mp hi
    obtain ⟨B,hB,hc,hbu⟩ := (hH U hU).1.pick hsym hu
    exact ⟨B,mem_filter.mpr ⟨hB,mem_biUnion.mpr ⟨u,hbu,hui⟩⟩,hc⟩
  refine (peel w R hw H₁ K hpick).trans ?_
  rw [load, Finset.mul_sum]
  refine sum_le_sum fun B _ => ?_
  have hs : ∀ U ∈ residual R H₁ B, Remnant R G U ∧ U.card ≤ n ∧
      Attached f (A ∪ B.biUnion f) U := by
    intro U hU
    obtain ⟨S,hS,hc,rfl⟩ := mem_residual R hU
    obtain ⟨ht,hn,ha,_⟩ := hH S (mem_filter.mp hS).1
    exact ⟨ht.remove hsym hc,(card_le_card sdiff_subset).trans hn,ha.remove B⟩
  rw [raised, mul_left_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_left ((attached_sum w f R G q hsym hw hq hload n _ _ hs).trans
    (pow_le_pow_right₀ hq (card_union_le _ _))) (wt_nonneg w hw _)

variable [Fintype ι]

/-- A site-connected collection with several R-components pays two loads.
The first peel leaves a nonempty attached collection. -/
theorem pair_sum (hsym : ∀ u v, R u v → R v u) (hw : ∀ u, 0 ≤ w u)
    (hq : 1 ≤ q) (hload : AtSites w f R G q)
    (hG : ∀ S ∈ G, S.Nonempty ∧ Joined f S ∧ ¬ Linked R S) :
    ∑ S ∈ G, wt w S ≤ ∑ i, load w f R G q i ^ 2 := by
  have hpick : ∀ S ∈ G, ∃ B ∈ blocks R G, Closed R S B := by
    intro S hS
    obtain ⟨u,hu⟩ := (hG S hS).1
    have hm : Remnant R G S := ⟨S,hS,Closed.refl _⟩
    obtain ⟨B,hB,hc,_⟩ := hm.pick hsym hu
    exact ⟨B,hB,hc⟩
  refine (peel w R hw G (blocks R G) hpick).trans (le_trans (b :=
    ∑ B ∈ blocks R G, raised w f q B * ∑ i ∈ B.biUnion f, load w f R G q i) ?_ ?_)
  · refine sum_le_sum fun B hB => ?_
    rw [raised, mul_assoc]
    refine mul_le_mul_of_nonneg_left
      (nonempty_attached_sum w f R G q hsym hw hq hload (∑ S ∈ G, S.card) _ _ ?_)
      (wt_nonneg w hw B)
    intro U hU
    obtain ⟨S,hS,hc,rfl⟩ := mem_residual R hU
    have hr : Remnant R G S := ⟨S,hS,Closed.refl _⟩
    refine ⟨hr.remove hsym hc,(card_le_card sdiff_subset).trans
      (single_le_sum (f := fun S => S.card) (fun _ _ => Nat.zero_le _) hS),
      (hG S hS).2.1.remove hc.1 (block_nonempty hB),?_⟩
    obtain ⟨_,_,hB'⟩ := mem_biUnion.mp hB
    have hl : Linked R B := (mem_filter.mp hB').2.2
    by_contra he
    have hsub : S ⊆ B := fun x hx => by
      by_contra h
      exact he ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩
    exact (hG S hS).2.2 ((Subset.antisymm hc.1 hsub) ▸ hl)
  · have he (i : ι) : load w f R G q i ^ 2 =
        ∑ B ∈ blocks R G, if i ∈ B.biUnion f then raised w f q B * load w f R G q i else 0 := by
      rw [← sum_filter, ← sum_mul, sq]
      rfl
    simp_rw [he]
    rw [Finset.sum_comm (s := univ)]
    refine sum_le_sum fun B _ => ?_
    rw [← sum_filter,filter_mem_eq_inter, univ_inter, Finset.mul_sum]

variable (g : α → Finset ι)

def reduced (h : ι → ℝ) (u : α) : ℝ := w u * Real.exp (-(∑ i ∈ g u, h i))

omit [DecidableEq α] [DecidableEq ι] [Fintype ι] in
lemma wt_reduced (h : ι → ℝ) (B : Finset α) :
    wt (reduced w g h) B = wt w B * Real.exp (-(∑ u ∈ B, ∑ i ∈ g u, h i)) := by
  simp only [wt, reduced, prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib]

lemma load_reduced (hw : ∀ u, 0 ≤ w u) (hq : 0 ≤ q)
    (hg : ∀ B ∈ blocks R G, B.biUnion f ⊆ B.biUnion g)
    (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i) (i : ι) :
    load (reduced w g h) f R G q i ≤ load w f R G q i * Real.exp (-h i) := by
  unfold load
  rw [Finset.sum_mul]
  refine sum_le_sum fun B hB => ?_
  obtain ⟨hB,hi⟩ := mem_filter.mp hB
  obtain ⟨u,hu,hui⟩ := mem_biUnion.mp (hg B hB hi)
  have hi' : h i ≤ ∑ v ∈ B, ∑ j ∈ g v, h j :=
    (single_le_sum (f := h) (fun j _ => hh j) hui).trans
      (single_le_sum (f := fun v => ∑ j ∈ g v, h j) (fun _ _ => sum_nonneg fun j _ => hh j) hu)
  rw [raised,raised,wt_reduced,mul_right_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hi'))
    (mul_nonneg (wt_nonneg w hw B) (pow_nonneg hq _))

omit [DecidableEq α] [Fintype ι] in
lemma cost_overlap (N : ℕ) (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i) (S : Finset α)
    (hsub : S.biUnion g ⊆ S.biUnion f)
    (hcnt : ∀ i, (S.filter (fun u => i ∈ g u)).card ≤ N) :
    (∑ u ∈ S, ∑ i ∈ g u, h i) ≤ ∑ i ∈ S.biUnion f, (N : ℝ) * h i := by
  have he (u) (hu : u ∈ S) :
      ∑ i ∈ g u, h i = ∑ i ∈ S.biUnion f, if i ∈ g u then h i else 0 := by
    rw [← sum_filter]
    have hs : g u ⊆ S.biUnion f := fun i hi => hsub (mem_biUnion.mpr ⟨u,hu,hi⟩)
    congr 1
    ext i
    exact ⟨fun hi => mem_filter.mpr ⟨hs hi,hi⟩,fun hi => (mem_filter.mp hi).2⟩
  rw [sum_congr rfl he, Finset.sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt i) (hh i)

/-- A single site price handles arbitrary joined families. Only the
arrow-component square sum remains. The charged footprints g may omit
all targets carried by another record in the same arrow component. -/
theorem discounted_pair_overlap (N : ℕ)
    (hsym : ∀ u v, R u v → R v u) (hw : ∀ u, 0 ≤ w u) (hq : 1 < q)
    (hG : ∀ S ∈ G, S.Nonempty ∧ Joined f S ∧ ¬ Linked R S)
    (hg : ∀ B ∈ blocks R G, B.biUnion f ⊆ B.biUnion g)
    (hsub : ∀ S ∈ G, S.biUnion g ⊆ S.biUnion f)
    (hcnt : ∀ S ∈ G, ∀ i, (S.filter (fun u => i ∈ g u)).card ≤ N) :
    ∃ H : ι → ℝ, (∀ i, 0 ≤ H i) ∧
      (∑ i, H i) + (∑ S ∈ G, wt w S * Real.exp (-(∑ i ∈ S.biUnion f, H i))) ≤
        (1 + (N : ℝ) / (q - 1)^2) * ∑ i, (load w f R G q i)^2 := by
  let p := load w f R G q
  let h := fun i => (p i / (q - 1))^2
  have hh (i) : 0 ≤ h i := sq_nonneg _
  have hs : 0 < q - 1 := sub_pos.mpr hq
  have hq0 := zero_le_one.trans hq.le
  have hp (i) : 0 ≤ p i := load_nonneg w f R G q hw hq0 i
  let v := reduced w g h
  have hv (u) : 0 ≤ v u := mul_nonneg (hw u) (Real.exp_pos _).le
  have hu (i) : load v f R G q i ≤ p i * Real.exp (-h i) :=
    load_reduced w f R G q g hw hq0 hg h hh i
  have hload : AtSites v f R G q := by
    intro i
    refine (hu i).trans ?_
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm (q-1)]
    apply (div_le_iff₀ hs).mp
    refine le_trans ?_ (Real.add_one_le_exp (h i))
    unfold h
    nlinarith only [sq_nonneg (p i / (q-1) - 1/2 : ℝ)]
  have hvp (i) : load v f R G q i ≤ p i := (hu i).trans
    (mul_le_of_le_one_right (hp i) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hh i))))
  have htot : ∑ S ∈ G, wt w S * Real.exp (-(∑ i ∈ S.biUnion f, (N : ℝ) * h i)) ≤
      ∑ i, (p i)^2 := by
    refine le_trans ?_ ((pair_sum v f R G q hsym hv hq.le hload hG).trans
      (sum_le_sum fun i _ => pow_le_pow_left₀ (load_nonneg v f R G q hv hq0 i) (hvp i) 2))
    refine sum_le_sum fun S hS => ?_
    change _ ≤ wt (reduced w g h) S
    rw [wt_reduced]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (cost_overlap f g N h hh S (hsub S hS) (hcnt S hS)))) (wt_nonneg w hw S)
  refine ⟨fun i => (N : ℝ) * h i,fun i => mul_nonneg (by positivity) (hh i),?_⟩
  have hsum : ∑ i, (N : ℝ) * h i = (N : ℝ) / (q-1)^2 * ∑ i, (p i)^2 := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold h
    rw [div_pow]
    ring
  rw [hsum,add_mul,one_mul,add_comm]
  exact add_le_add htot le_rfl


omit [DecidableEq α] [Fintype ι] in
lemma cost_twice (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i) (S : Finset α)
    (hsub : S.biUnion g ⊆ S.biUnion f)
    (htwo : ∀ i, (S.filter (fun u => i ∈ g u)).card ≤ 2) :
    (∑ u ∈ S, ∑ i ∈ g u, h i) ≤ ∑ i ∈ S.biUnion f, 2 * h i :=
  cost_overlap f g 2 h hh S hsub htwo

/-- A single site price handles arbitrary joined families. Only the
arrow-component square sum remains. The charged footprints g may omit
all targets carried by another record in the same arrow component. -/
theorem discounted_pair_sum
    (hsym : ∀ u v, R u v → R v u) (hw : ∀ u, 0 ≤ w u) (hq : 1 < q)
    (hG : ∀ S ∈ G, S.Nonempty ∧ Joined f S ∧ ¬ Linked R S)
    (hg : ∀ B ∈ blocks R G, B.biUnion f ⊆ B.biUnion g)
    (hsub : ∀ S ∈ G, S.biUnion g ⊆ S.biUnion f)
    (htwo : ∀ S ∈ G, ∀ i, (S.filter (fun u => i ∈ g u)).card ≤ 2) :
    ∃ H : ι → ℝ, (∀ i, 0 ≤ H i) ∧
      (∑ i, H i) + (∑ S ∈ G, wt w S * Real.exp (-(∑ i ∈ S.biUnion f, H i))) ≤
        (1 + 2 / (q - 1)^2) * ∑ i, (load w f R G q i)^2 :=
  discounted_pair_overlap w f R G q g 2 hsym hw hq hG hg hsub htwo

end CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Cluster
end

/-! Arrow connectivity depends only on the terminal marks and targets.
It therefore persists through signed changes of B22 alternatives. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Classical CA2 ReadoutAsm altAgy.W2 P16K2Skeptic.DartCX

set_option autoImplicit false
set_option maxHeartbeats 450000

variable {d t : ℕ}

def touches (u v : ℕ × Finset ℕ) : Prop := u.1 ∈ v.2 ∨ v.1 ∈ u.2

def wired (c : List (Part d t)) : Prop :=
  Cluster.Linked touches (c.map fun I => (I.recd.base.tmark,I.recd.base.tgts)).toFinset

def node (u : CanonPart d t) := (u.core.recd.base.tmark, u.core.recd.base.tgts)

def adj (u v : CanonPart d t) : Prop := touches (node u) (node v)

def records (L : Plan d) (p : Par) (c : List (Part d t)) : Finset (CanonPart d t) :=
  (c.map (canonPart L p)).toFinset

lemma image_records (L : Plan d) (p : Par) (c : List (Part d t)) :
    (records L p c).image node =
      (c.map fun I => (I.recd.base.tmark,I.recd.base.tgts)).toFinset := by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨I,hI,rfl⟩)
  · intro hz
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact mem_image.mpr ⟨canonPart L p I, List.mem_toFinset.mpr (List.mem_map_of_mem hI),rfl⟩

theorem wired_of_linked (L : Plan d) (p : Par) (c : List (Part d t))
    (hl : Cluster.Linked adj (records L p c)) : wired c := by
  unfold wired
  rw [← image_records L p c]
  refine ⟨hl.1.image _,fun B hb hn => Subset.antisymm hb.1 ?_⟩
  let A := (records L p c).filter fun u => node u ∈ B
  have ha : Cluster.Closed adj (records L p c) A := by
    refine ⟨filter_subset _ _,fun u hu v hv huv => mem_filter.mpr
      ⟨hv,hb.2 (node u) (mem_filter.mp hu).2 (node v) (mem_image_of_mem _ hv) huv⟩⟩
  have hne : A.Nonempty := by
    obtain ⟨b,hb'⟩ := hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (hb.1 hb')
    exact ⟨u,mem_filter.mpr ⟨hu,hb'⟩⟩
  intro b h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  have hu' : u ∈ A := (hl.2 A ha hne).symm ▸ hu
  exact (mem_filter.mp hu').2

theorem linked_of_wired (L : Plan d) (p : Par) (c : List (Part d t))
    (hinj : Set.InjOn node (records L p c : Set (CanonPart d t))) (hw : wired c) :
    Cluster.Linked adj (records L p c) := by
  unfold wired at hw
  rw [← image_records L p c] at hw
  refine ⟨image_nonempty.mp hw.1,fun A ha hn => Subset.antisymm ha.1 ?_⟩
  have hb : Cluster.Closed touches ((records L p c).image node) (A.image node) := by
    refine ⟨image_subset_image ha.1,?_⟩
    intro x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (ha.2 u hu v hv hxy)
  intro v hv
  have hm : node v ∈ A.image node := by
    rw [hw.2 _ hb (hn.image _)]
    exact mem_image_of_mem _ hv
  obtain ⟨u,hu,he⟩ := mem_image.mp hm
  exact (hinj (ha.1 hu) hv he) ▸ hu

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end

/-! Multiplicity of the site charge for arrow clusters.
Positions need only lie in the pad. At a given time, at most one
record outside its pad can reach it through a window. If two could,
the later pad's mark would be forbidden by the earlier window. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow

open Finset Classical AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d t m : ℕ}

def sites (L : Plan d) (u : CanonPart d t) : Finset (Fin (t+1)) :=
  Fibre.sites L u.core

def localSites (L : Plan d) (u : CanonPart d t) : Finset (Fin (t+1)) :=
  univ.filter fun i => i.val ∈ u.core.recd.base.pad L.block.toV1 ∪ u.core.recd.base.wins

section Placement

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {idx : P21.Path.Index d x.t} {c : List (Part d x.t)}

open private P16.altAgy.W2.block_bounds_of_group P16.altAgy.W2.mem_product_forall
  from CritFPTAS.CA1V2_P16_alt_agy_W2Decor

/-- The extra anchor in Fibre.sites is already covered by the pad. -/
lemma anchor (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hpl : (idx, c) ∈ P21.Occurrence.placed L p x w) {I : Part d x.t} (hI : I ∈ c) :
    min x.t I.recd.base.term.s ∈ I.recd.base.pad L.block.toV1 := by
  obtain ⟨⟨hidx, hsp⟩, hcomp⟩ := (P21.Occurrence.placed_mem L p x w).mp hpl
  have hne : c ≠ [] := fun he => by simp [he] at hI
  obtain ⟨hc, hv⟩ := hcomp.resolve_left hne
  let P := permanents x.P w
  let a := P21.Path.replayAt L p x P idx
  obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x w) hidx hsp
  have hImem : I.hist ∈ bs.map (D4.restrictTo L.block.g p.R a) := by
    rw [← hlay]; exact List.mem_map_of_mem hI
  obtain ⟨B, hB, hBI⟩ := List.mem_map.mp hImem
  obtain ⟨hfirst, hlast, _, _, _, _⟩ := P21.Extraction.shape hc hI hBI.symm
  have ha_mem : a ∈ P3.layer L p x w (rounds L p x P) := P21.Slice.final_mem hidx
  have ha_inv := (P3.layer_valid p x L w hr hg ha_mem).1
  obtain ⟨_, _, hterm⟩ := P16.altAgy.W2.block_bounds_of_group a a.work []
    (P3.separated ha_inv.gap ha_inv.lohi) ha_inv.lohi
    (fun u hu => (ha_inv.pos u hu).2) (by simp) (by simp) (by simp) hbs B hB
  have hterm_s : I.recd.base.term.s = B.terminal.lo := by
    obtain ⟨fs, hfs, h1⟩ := List.mem_flatMap.mp hc
    obtain ⟨wired, hwire, h2⟩ := List.mem_filterMap.mp h1
    dsimp only at h2
    split at h2
    · cases h2
      obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hI
      obtain ⟨F, hF, hGF⟩ := P16.altAgy.W2.mem_product_forall hwire G hG
      obtain ⟨h', _, hFh⟩ := P16.altAgy.W2.mem_product_forall hfs F hF
      obtain ⟨qs, _, hGeq⟩ := List.mem_map.mp hGF
      obtain ⟨slot, _, hF1⟩ := List.mem_flatMap.mp hFh
      obtain ⟨front, _, hF2⟩ := List.mem_flatMap.mp hF1
      obtain ⟨back, _, hFeq⟩ := List.mem_map.mp hF2
      have hheq : h' = D4.restrictTo L.block.g p.R a B := by
        have : (D4.emit L x w (D4.matrix wired) G).hist = h' := by
          show G.hist = h'; rw [← hGeq, ← hFeq]
        exact this.symm.trans hBI.symm
      have ht_eq : D4.terminal h' = B.terminal := by
        rw [hheq]; simp [D4.terminal, D4.restrictTo, D4.Block.work]
      show G.recd.base.term.s = B.terminal.lo
      rw [← hGeq, ← hFeq]
      change (D4.termRec p.R h'.src (D4.terminal h')).s = B.terminal.lo
      rw [ht_eq]
      cases B.terminal <;> rfl
    · simp at h2
  have hl : I.recd.base.term.s ≤ I.recd.base.last := by rw [hlast,hterm_s]; exact hterm.2
  have ht : I.recd.base.last ≤ x.t := ((hv.1 I hI).1).last_le (by omega)
  rw [min_eq_right (hl.trans ht)]
  exact mem_pad_of_Icc (show 1 ≤ L.block.g by omega) (by rw [hfirst,hterm_s]; exact hterm.1) hl

lemma valid_of_records (hpl : (idx, c) ∈ P21.Occurrence.placed L p x w) (hc : c ≠ []) :
    D4.valid L x w c :=
  (((P21.Occurrence.placed_mem L p x w).mp hpl).2.resolve_left hc).2

lemma localSites_union (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hpl : (idx, c) ∈ P21.Occurrence.placed L p x w)
    {B : Finset (CanonPart d x.t)} (hc : Cluster.Closed adj (records L p c) B) :
    B.biUnion (sites L) ⊆ B.biUnion (localSites L) := by
  intro i hi
  obtain ⟨u,hu,hiu⟩ := mem_biUnion.mp hi
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hc.1 hu))
  change i ∈ Fibre.sites L I at hiu
  rcases mem_insert.mp hiu with he | hi
  · refine mem_biUnion.mpr ⟨_,hu,mem_filter.mpr ⟨mem_univ _,mem_union_left _ ?_⟩⟩
    rw [he]
    exact anchor (I := I) hr hg hpl hI
  rcases mem_union.mp (mem_filter.mp hi).2 with h | h
  · exact mem_biUnion.mpr ⟨_,hu,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hv := valid_of_records hpl (List.ne_nil_of_mem hI)
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hI
  obtain ⟨b,_,he⟩ := hv.2.2.2.2.2.1 a (mem_univ _) i.val h
  have hb : c.get b ∈ c := List.get_mem c b
  have hin : canonPart L p (c.get b) ∈ records L p c :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hb)
  have ht : (c.get b).recd.base.tmark = i.val := he
  have hlink : adj (canonPart L p (c.get a)) (canonPart L p (c.get b)) :=
    Or.inr (show (c.get b).recd.base.tmark ∈ (c.get a).recd.base.tgts by rw [ht]; exact h)
  refine mem_biUnion.mpr ⟨_,hc.2 _ hu _ hin hlink,mem_filter.mpr
    ⟨mem_univ _,mem_union_left _ ?_⟩⟩
  exact (inPad_of_placed hr hg hpl hb).marks_sub _ (mem_insert.mpr (Or.inl ht.symm))

lemma localSites_sub (L : Plan d) (S : Finset (CanonPart d t)) :
    S.biUnion (localSites L) ⊆ S.biUnion (sites L) := by
  intro i hi
  obtain ⟨u,hu,hi⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨u,hu,mem_insert_of_mem
    (mem_filter.mpr ⟨mem_univ _,mem_union_left _ (mem_filter.mp hi).2⟩)⟩

lemma mem_wins {I : IRec d} {i : ℕ} (hi : i ∈ I.wins) :
    ∃ r ∈ I.rows, i ∈ r.suppWin := by
  unfold IRec.wins at hi
  generalize I.rows = rs at hi ⊢
  induction rs with
  | nil => simp at hi
  | cons r rs ih =>
    rw [List.map_cons,List.foldr_cons] at hi
    rcases mem_union.mp hi with hi | hi
    · exact ⟨r,List.mem_cons_self,hi⟩
    obtain ⟨s,hs,hi⟩ := ih hi
    exact ⟨s,List.mem_cons_of_mem _ hs,hi⟩

lemma left_of_window {I : Part d t} {i : ℕ} (hp : InPad L I)
    (hi : i ∈ I.recd.base.wins) (hn : i ∉ I.recd.base.pad L.block.toV1) :
    I.recd.base.tmark < i ∧ ∀ j, I.recd.base.tmark < j → j < i →
      j ∉ I.recd.base.pad L.block.toV1 → j ∈ I.recd.base.forb := by
  obtain ⟨r,hr,hi⟩ := mem_wins hi
  have hpos := hp.pos_sub r hr
  have hm := hp.marks_sub _ (mem_insert_self _ _)
  unfold RowD.suppWin at hi
  cases h : r.alt with
  | none => simp [h] at hi
  | some a =>
    rw [h] at hi
    simp only [IRec.pad,padIv, mem_Icc] at hpos hm hn hi
    refine ⟨by omega,fun j hj hj' hjp => ?_⟩
    simp only [IRec.pad,padIv,mem_Icc] at hjp
    refine P7K.S1.forbWin_sub _ _ hr ?_
    obtain ⟨n,b⟩ := a
    cases b <;> simp only [RowD.forbWin,h,mem_Icc] <;> omega

lemma records_two (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hpl : (idx, c) ∈ P21.Occurrence.placed L p x w) (hne : c ≠ [])
    (i : Fin (x.t+1)) :
    ((records L p c).filter (fun u => i ∈ localSites L u)).card ≤ 2 := by
  have hv := valid_of_records hpl hne
  let P := fun a : Fin c.length => (c.get a).recd.base.pad L.block.toV1
  let W := fun a : Fin c.length => (c.get a).recd.base.wins
  let tmk := fun a : Fin c.length => (c.get a).recd.base.tmark
  have hdis {a b : Fin c.length} (hne : a ≠ b) : Disjoint (P a) (P b) :=
    hv.2.2.1 a (mem_univ _) b (mem_univ _) hne
  have hmark (a : Fin c.length) : tmk a ∈ P a :=
    (inPad_of_placed hr hg hpl (List.get_mem c a)).marks_sub _ (mem_insert_self _ _)
  have hleft (a : Fin c.length) (ha : i.val ∈ W a) (hpa : i.val ∉ P a) :=
    left_of_window (inPad_of_placed hr hg hpl (List.get_mem c a)) ha hpa
  have hlt (a b : Fin c.length) (ha : i.val ∈ W a) (hpa : i.val ∉ P a)
      (hb : i.val ∈ W b) (hpb : i.val ∉ P b) (hlt : tmk a < tmk b) : False := by
    have hab : a ≠ b := fun he => (ne_of_lt hlt) (congrArg tmk he)
    have hf : tmk b ∈ (c.get a).recd.base.forb :=
      (hleft a ha hpa).2 _ hlt (hleft b hb hpb).1
        (fun h => disjoint_left.mp (hdis hab) h (hmark b))
    have hm : tmk b ∈ (c.get b).recd.base.marks := mem_insert_self _ _
    exact disjoint_left.mp (hv.2.2.2.1 a (mem_univ _) b (mem_univ _)) hm hf
  let A := univ.filter fun a => i.val ∈ P a
  let B := univ.filter fun a => i.val ∈ W a ∧ i.val ∉ P a
  have hA : A.card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    by_contra h
    exact disjoint_left.mp (hdis h) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hB : B.card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨_,hw,hp⟩ := mem_filter.mp ha
    obtain ⟨_,hw',hp'⟩ := mem_filter.mp hb
    rcases lt_trichotomy (tmk a) (tmk b) with hl | he | hl
    · exact (hlt a b hw hp hw' hp' hl).elim
    · by_contra hn
      exact disjoint_left.mp (hdis hn) (he ▸ hmark a : tmk b ∈ P a) (hmark b)
    · exact (hlt b a hw' hp' hw hp hl).elim
  have hsub : (records L p c).filter (fun u => i ∈ localSites L u) ⊆
      (A ∪ B).image (fun a => canonPart L p (c.get a)) := by
    intro u hu
    obtain ⟨hu,hi⟩ := mem_filter.mp hu
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hI
    refine mem_image.mpr ⟨a,?_,rfl⟩
    by_cases hp : i.val ∈ P a
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hp⟩)
    · have hw : i.val ∈ W a := (mem_union.mp (mem_filter.mp hi).2).resolve_left hp
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hw,hp⟩)
  exact (card_le_card hsub).trans (card_image_le.trans
    ((card_union_le _ _).trans (Nat.add_le_add hA hB)))

lemma records_node_inj (hpl : (idx, c) ∈ P21.Occurrence.placed L p x w) (hne : c ≠ []) :
    Set.InjOn node (records L p c : Set (CanonPart d x.t)) := by
  intro u hu v hv h
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hI
  obtain ⟨b,rfl⟩ := List.mem_iff_get.mp hJ
  have ht : (c.get a).recd.base.tmark = (c.get b).recd.base.tmark := congrArg Prod.fst h
  have he : a = b := (valid_of_records hpl hne).2.2.2.2.2.2.2.2.2.2.1 a (mem_univ _)
    b (mem_univ _) ht
  rw [he]

lemma sites_union (L : Plan d) (p : Par) (c : List (Part d t)) :
    (records L p c).biUnion (sites L) = Fibre.footprint L c := by
  ext i
  rw [mem_footprint_iff]
  constructor
  · intro hi
    obtain ⟨u,hu,hi⟩ := mem_biUnion.mp hi
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    exact ⟨I,hI,hi⟩
  · rintro ⟨I,hI,hi⟩
    exact mem_biUnion.mpr ⟨canonPart L p I,List.mem_toFinset.mpr (List.mem_map_of_mem hI),hi⟩

lemma joined (L : Plan d) (p : Par) (c : List (Part d t)) (hc : CutConnected L c) :
    Cluster.Joined (sites L) (records L p c) := by
  intro T ht hn hc'
  let g := canonPart (t := t) L p
  let test : Part d t → Bool := fun I => decide (g I ∈ T)
  have hmem (I : Part d t) (hI : I ∈ c) : g I ∈ records L p c :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hI)
  have hf : c.filter test ≠ [] := by
    obtain ⟨u,hu⟩ := hn
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (ht hu))
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hI,decide_eq_true hu⟩)
  have hb : c.filter (fun I => !test I) ≠ [] := by
    obtain ⟨u,hu⟩ := hc'
    obtain ⟨hs,hnt⟩ := mem_sdiff.mp hu
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    have hm : I ∈ c.filter (fun I => !test I) :=
      List.mem_filter.mpr ⟨hI,by simp [test,g,hnt]⟩
    exact List.ne_nil_of_mem hm
  have hnsep : ¬ Disjoint (Fibre.footprint L (c.filter test))
      (Fibre.footprint L (c.filter fun I => !test I)) :=
    fun hdis => (hc.2 test hdis).elim hf hb
  obtain ⟨i,ha,hb'⟩ := not_disjoint_iff.mp hnsep
  obtain ⟨I,hI,hi⟩ := (mem_footprint_iff _ _ _).mp ha
  obtain ⟨J,hJ,hj⟩ := (mem_footprint_iff _ _ _).mp hb'
  obtain ⟨hjc,hjT⟩ := List.mem_filter.mp hJ
  have hT : g I ∈ T := of_decide_eq_true (List.mem_filter.mp hI).2
  have hNT : g J ∉ T := by simpa [test] using hjT
  exact ⟨i,mem_biUnion.mpr ⟨g I,hT,hi⟩,
    mem_biUnion.mpr ⟨g J,mem_sdiff.mpr ⟨hmem J hjc,hNT⟩,hj⟩⟩

end Placement

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => plan hd Q ε h
local notation "Γ₀" => CutOptComp hd Q ε h p x w
set_option quotPrecheck false in
local notation "R₀" => (fun c : Γ₀ => records L₀ p c.1.1.2)

def families (B : Finset Γ₀) := B.image R₀

/-- The single-component square required for several-component placements.
Only time sites enter the extra charge. -/
def loadSq (B : Finset Γ₀) (v : CanonPart d x.t → ℝ) (q : ℝ) :=
  ∑ i : Fin (x.t+1), Cluster.load v (sites L₀) adj (families hd Q ε h p x w B) q i ^ 2

theorem discounted (hx : OK (L₀).K ε p x) (hr : 1 ≤ p.R) (hg : 2 ≤ (L₀).block.g)
    (B : Finset Γ₀) (hB : ∀ c ∈ B, ¬ wired c.1.1.2)
    (v : CanonPart d x.t → ℝ) (hv : ∀ u, 0 ≤ v u) (q : ℝ) (hq : 1 < q) :
    ∃ H : Fin (x.t+1) → ℝ, (∀ i, 0 ≤ H i) ∧
      (∑ i, H i) + (∑ c ∈ B, Cluster.wt v (R₀ c) *
        Real.exp (-(∑ i ∈ Fibre.footprint L₀ c.1.1.2, H i))) ≤
        (1 + 2 / (q - 1)^2) * loadSq hd Q ε h p x w B v q := by
  let G := families hd Q ε h p x w B
  have hinj : Function.Injective R₀ := by
    intro c c' he
    exact Subtype.ext (placed_canon_toFinset_injective hd Q ε h p x w hx he)
  have hG : ∀ S ∈ G, S.Nonempty ∧ Cluster.Joined (sites L₀) S ∧ ¬ Cluster.Linked adj S := by
    intro S hS
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hS
    refine ⟨?_,joined L₀ p _ c.2.2,fun hl => hB c hc (wired_of_linked L₀ p _ hl)⟩
    obtain ⟨I,hI⟩ := List.exists_mem_of_ne_nil _ c.2.2.1
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem (f := canonPart L₀ p) hI)⟩
  have hb : ∀ T ∈ Cluster.blocks adj G, T.biUnion (sites L₀) ⊆ T.biUnion (localSites L₀) := by
    intro T hT
    obtain ⟨S,hS,ht⟩ := mem_biUnion.mp hT
    obtain ⟨c,_,rfl⟩ := mem_image.mp hS
    exact localSites_union hr hg c.1.2 (mem_filter.mp ht).2.1
  have htwo : ∀ S ∈ G, ∀ i, (S.filter (fun u => i ∈ localSites L₀ u)).card ≤ 2 := by
    intro S hS
    obtain ⟨c,_,rfl⟩ := mem_image.mp hS
    exact records_two hr hg c.1.2 c.2.2.1
  obtain ⟨H,hH,hb⟩ := Cluster.discounted_pair_sum v (sites L₀) adj G q (localSites L₀)
    (fun _ _ => Or.symm) hv hq hG hb (fun S _ => localSites_sub L₀ S) htwo
  refine ⟨H,hH,?_⟩
  unfold G families at hb
  rw [sum_image hinj.injOn] at hb
  simp only [sites_union] at hb
  exact hb

local notation "F₀" => (P16K.V2CX.sites hd Q ε h p x w)

/-- Add the time discount to a pre-existing error discount, retaining
the exact footprint tilt, including output darts. -/
theorem log_price (hx : OK (L₀).K ε p x) (hr : 1 ≤ p.R) (hg : 2 ≤ (L₀).block.g)
    (B : Finset Γ₀) (hB : ∀ c ∈ B, ¬ wired c.1.1.2)
    (v : CanonPart d x.t → ℝ) (hv : ∀ u, 0 ≤ v u) (q : ℝ) (hq : 1 < q)
    (R : Γ₀ → ℝ) (hR : ∀ c, 0 ≤ R c) (δ : ℝ) (K : Site' x → ℝ)
    (hK : ∀ i, 0 ≤ K i)
    (hprice : ∀ c ∈ B, NormCX.Split.discounted F₀ R δ K c ≤ Cluster.wt v (R₀ c)) :
    ∃ H : Site' x → ℝ, (∀ i, 0 ≤ H i) ∧
      (∑ i, H i) + (∑ c ∈ B, Real.log (1 + NormCX.Split.discounted F₀ R δ H c)) ≤
        (∑ i, K i) + (1 + 2 / (q - 1)^2) * loadSq hd Q ε h p x w B v q := by
  obtain ⟨X,hX,ht⟩ := discounted hd Q ε h p x w hx hr hg B hB v hv q hq
  let Y : Site' x → ℝ := Sum.elim X (fun _ => 0)
  have hy (i : Site' x) : 0 ≤ Y i := by cases i; exact hX _; exact le_rfl
  have hsum : (∑ i, (K + Y) i) = (∑ i, K i) + ∑ i, X i := by
    rw [show ∑ i, (K + Y) i = (∑ i, K i) + ∑ i, Y i from sum_add_distrib]
    simp only [Fintype.sum_sum_type,Y,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero]
  refine ⟨K + Y,fun i => add_nonneg (hK i) (hy i),?_⟩
  rw [hsum,add_assoc]
  refine add_le_add le_rfl (le_trans (add_le_add le_rfl ?_) ht)
  refine sum_le_sum fun c hc => ?_
  have he : ∑ i ∈ F₀ c, Y i = ∑ i ∈ Fibre.footprint L₀ c.1.1.2, X i := by
    rw [P16K.V2CX.sites,footprint'_eq_union,sum_union (by simp [Finset.disjoint_left]),sum_image
      (show Set.InjOn Sum.inl _ from Sum.inl_injective.injOn),sum_image
      (show Set.InjOn Sum.inr _ from Sum.inr_injective.injOn)]
    simp [Y]
  refine (Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos
    (NormCX.Split.discounted_nn F₀ R δ hR (K+Y) c))).trans ?_
  rw [add_comm,add_sub_cancel_right]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hprice c hc) (Real.exp_pos _).le)
  unfold NormCX.Split.discounted
  simp only [Pi.add_apply,sum_add_distrib,he,neg_add,Real.exp_add]
  exact le_of_eq (by ring)

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
