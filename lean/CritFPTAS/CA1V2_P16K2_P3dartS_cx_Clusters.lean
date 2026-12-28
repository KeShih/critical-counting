import CritFPTAS.CA1V2_P16_alt_agy_OptVar

/-!
# Summing over the components joined by support overlaps

A family of records is connected by its time sites. Its arrow edges give
a finer partition. Erase a whole arrow component at a time, preserving
all its incidence matches. The initial component carries the marked
edge. At later steps it suffices to bound a sum through one time site.
The two local sums are over connected arrow diagrams, with no ordering
of their children. The proof uses the removal argument of
altNamed.Polymer.cost_peel and the covering sum of altAgy.OptVar.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Cluster
open Finset Classical

set_option autoImplicit false
set_option maxHeartbeats 550000
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

section Components

variable (R : α → α → Prop)

/-- A union of arrow components of a configuration. -/
def Closed (S B : Finset α) : Prop :=
  B ⊆ S ∧ ∀ u ∈ B, ∀ v ∈ S, R u v → v ∈ B

def Linked (S : Finset α) : Prop :=
  S.Nonempty ∧ ∀ B : Finset α, Closed R S B → B.Nonempty → B = S

variable {R}

lemma Closed.refl (S : Finset α) : Closed R S S :=
  ⟨Subset.rfl,fun _ _ _ hv _ => hv⟩

lemma Closed.trans {S U B : Finset α} (h : Closed R S U) (h' : Closed R U B) :
    Closed R S B :=
  ⟨h'.1.trans h.1,fun u hu v hv he =>
    h'.2 u hu v (h.2 u (h'.1 hu) v hv he) he⟩

lemma Closed.sdiff (hsym : ∀ u v, R u v → R v u) {S B : Finset α}
    (h : Closed R S B) : Closed R S (S \ B) := by
  refine ⟨sdiff_subset,fun u hu v hv he => mem_sdiff.mpr ⟨hv,fun hv' => ?_⟩⟩
  exact (mem_sdiff.mp hu).2 (h.2 v hv' u (mem_sdiff.mp hu).1 (hsym _ _ he))

lemma component (hsym : ∀ u v, R u v → R v u) {S : Finset α} {x : α} (hx : x ∈ S) :
    ∃ B, Closed R S B ∧ Linked R B ∧ x ∈ B := by
  let F := S.powerset.filter fun B => Closed R S B ∧ x ∈ B
  have hF : F.Nonempty :=
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,Closed.refl _,hx⟩⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image F Finset.card hF
  obtain ⟨hcl,hxB⟩ := (mem_filter.mp hB).2
  refine ⟨B,hcl,⟨⟨x,hxB⟩,?_⟩,hxB⟩
  intro T hT hne
  by_cases hxT : x ∈ T
  · exact eq_of_subset_of_card_le hT.1 (hmin T (mem_filter.mpr
      ⟨mem_powerset.mpr (hT.1.trans hcl.1),hcl.trans hT,hxT⟩))
  · have hc := hcl.trans (hT.sdiff hsym)
    have hm := hmin (B \ T) (mem_filter.mpr
      ⟨mem_powerset.mpr hc.1,hc,mem_sdiff.mpr ⟨hxB,hxT⟩⟩)
    have := card_pos.mpr hne
    have := card_sdiff_add_card_eq_card hT.1
    omega

variable (R) (G : Finset (Finset α))

def blocks : Finset (Finset α) :=
  G.biUnion fun S => S.powerset.filter fun B => Closed R S B ∧ Linked R B

def Remnant (U : Finset α) : Prop := ∃ S ∈ G, Closed R S U

variable {R G}

lemma Remnant.remove (hsym : ∀ u v, R u v → R v u) {U B : Finset α}
    (h : Remnant R G U) (hc : Closed R U B) : Remnant R G (U \ B) := by
  obtain ⟨S,hS,hSU⟩ := h
  exact ⟨S,hS,hSU.trans (hc.sdiff hsym)⟩

lemma Remnant.pick (hsym : ∀ u v, R u v → R v u) {U : Finset α}
    (h : Remnant R G U) {x : α} (hx : x ∈ U) :
    ∃ B ∈ blocks R G, Closed R U B ∧ x ∈ B := by
  obtain ⟨S,hS,hSU⟩ := h
  obtain ⟨B,hc,hl,hxB⟩ := component hsym hx
  have ht := hSU.trans hc
  exact ⟨B,mem_biUnion.mpr ⟨S,hS,mem_filter.mpr ⟨mem_powerset.mpr ht.1,ht,hl⟩⟩,hc,hxB⟩

lemma block_nonempty {B : Finset α} (h : B ∈ blocks R G) : B.Nonempty := by
  obtain ⟨_,_,hh⟩ := mem_biUnion.mp h
  exact (mem_filter.mp hh).2.2.1

end Components

section Front
variable (f : α → Finset ι)

/-- Each nonempty subfamily either meets the current set of sites or
shares a site with its complement. -/
def Attached (A : Finset ι) (U : Finset α) : Prop :=
  ∀ T ⊆ U, T.Nonempty → ∃ i ∈ T.biUnion f, i ∈ A ∨ i ∈ (U \ T).biUnion f

def Joined (S : Finset α) : Prop :=
  ∀ T ⊆ S, T.Nonempty → (S \ T).Nonempty →
    ∃ i ∈ T.biUnion f, i ∈ (S \ T).biUnion f

variable {f} {A : Finset ι} {U B : Finset α}
lemma Attached.drop {i : ι} (h : Attached f (insert i A) U) (hi : i ∉ U.biUnion f) :
    Attached f A U := by
  intro T ht hn
  obtain ⟨j,hj,hj'⟩ := h T ht hn
  refine ⟨j,hj,hj'.imp_left fun ha => (mem_insert.mp ha).resolve_left ?_⟩
  rintro rfl
  obtain ⟨u,hu,hju⟩ := mem_biUnion.mp hj
  exact hi (mem_biUnion.mpr ⟨u,ht hu,hju⟩)

lemma Attached.remove (h : Attached f A U) (B : Finset α) :
    Attached f (A ∪ B.biUnion f) (U \ B) := by
  intro T ht hn
  obtain ⟨i,hi,h'⟩ := h T (ht.trans sdiff_subset) hn
  refine ⟨i,hi,?_⟩
  rcases h' with ha|hr
  · exact Or.inl (mem_union_left _ ha)
  obtain ⟨u,hu,hiu⟩ := mem_biUnion.mp hr
  by_cases hb : u ∈ B
  · exact Or.inl (mem_union_right _ (mem_biUnion.mpr ⟨u,hb,hiu⟩))
  · obtain ⟨hu,hut⟩ := mem_sdiff.mp hu
    exact Or.inr (mem_biUnion.mpr ⟨u,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu,hb⟩,hut⟩,hiu⟩)

lemma Joined.remove (h : Joined f U) (hb : B ⊆ U) (hne : B.Nonempty) :
    Attached f (B.biUnion f) (U \ B) := by
  intro T ht hn
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi,hr⟩ := h T (ht.trans sdiff_subset) hn
    ⟨x,mem_sdiff.mpr ⟨hb hx,fun hxt => (mem_sdiff.mp (ht hxt)).2 hx⟩⟩
  obtain ⟨u,hu,hiu⟩ := mem_biUnion.mp hr
  refine ⟨i,hi,?_⟩
  by_cases hv : u ∈ B
  · exact Or.inl (mem_biUnion.mpr ⟨u,hv,hiu⟩)
  · obtain ⟨hu,hut⟩ := mem_sdiff.mp hu
    exact Or.inr (mem_biUnion.mpr ⟨u,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu,hv⟩,hut⟩,hiu⟩)

end Front

section Sums
variable (w : α → ℝ) (f : α → Finset ι) (R : α → α → Prop)

def wt (U : Finset α) := ∏ u ∈ U, w u
def raised (q : ℝ) (B : Finset α) := wt w B * q ^ (B.biUnion f).card

lemma wt_nonneg (hw : ∀ u, 0 ≤ w u) (U : Finset α) : 0 ≤ wt w U :=
  prod_nonneg fun u _ => hw u

def residual (H : Finset (Finset α)) (B : Finset α) :=
  (H.filter fun U => Closed R U B).image fun U => U \ B

lemma mem_residual {H : Finset (Finset α)} {B U : Finset α} (h : U ∈ residual R H B) :
    ∃ S ∈ H, Closed R S B ∧ U = S \ B := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp h
  exact ⟨S,(mem_filter.mp hS).1,(mem_filter.mp hS).2,rfl⟩

lemma peel (hw : ∀ u, 0 ≤ w u) (H K : Finset (Finset α))
    (hpick : ∀ U ∈ H, ∃ B ∈ K, Closed R U B) :
    ∑ U ∈ H, wt w U ≤ ∑ B ∈ K, wt w B * ∑ U ∈ residual R H B, wt w U := by
  refine (altAgy.sum_le_sum_filter_of_exists H K (fun B U => Closed R U B)
    (wt w) (wt_nonneg w hw) hpick).trans_eq ?_
  refine sum_congr rfl fun B _ => ?_
  have hinj : Set.InjOn (fun U : Finset α => U \ B)
      (↑(H.filter fun U => Closed R U B) : Set (Finset α)) := by
    intro U hU V hV he
    exact (sdiff_union_of_subset (mem_filter.mp hU).2.1).symm.trans
      ((congrArg (· ∪ B) he).trans (sdiff_union_of_subset (mem_filter.mp hV).2.1))
  rw [residual,sum_image hinj,Finset.mul_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [mul_comm]
  exact (prod_sdiff (mem_filter.mp hU).2.1).symm


variable (G : Finset (Finset α)) (q : ℝ)

/-- Local sum on the blocks touching a single site. -/
def AtSites : Prop :=
  ∀ i : ι, (∑ B ∈ (blocks R G).filter (fun B => i ∈ B.biUnion f), raised w f q B) ≤ q - 1

private lemma only_empty (H : Finset (Finset α)) (hempty : ∀ U ∈ H, U = ∅)
    (hw : ∀ u, 0 ≤ w u) :
    ∑ U ∈ H, wt w U ≤ 1 := by
  have hs : H ⊆ {∅} := fun U hU => mem_singleton.mpr (hempty U hU)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun U _ _ => wt_nonneg w hw U)).trans_eq ?_
  rw [sum_singleton,wt,prod_empty]

theorem attached_sum (hsym : ∀ u v, R u v → R v u) (hw : ∀ u, 0 ≤ w u)
    (hq : 1 ≤ q) (hload : AtSites w f R G q) (n : ℕ) (A : Finset ι) (H : Finset (Finset α))
    (hH : ∀ U ∈ H, Remnant R G U ∧ U.card ≤ n ∧ Attached f A U) :
    ∑ U ∈ H, wt w U ≤ q ^ A.card := by
  induction n generalizing A H with
  | zero =>
    refine (only_empty w H ?_ hw).trans (one_le_pow₀ hq)
    exact fun U hU => card_eq_zero.mp (Nat.eq_zero_of_le_zero (hH U hU).2.1)
  | succ n ih =>
    induction A using Finset.induction_on generalizing H with
    | empty =>
      rw [card_empty,pow_zero]
      refine only_empty w H ?_ hw
      intro U hU
      by_contra hn
      obtain ⟨i,_,hi⟩ := (hH U hU).2.2 U Subset.rfl (nonempty_iff_ne_empty.mpr hn)
      simp at hi
    | @insert i A hi ihA =>
      let K := (blocks R G).filter (fun B => i ∈ B.biUnion f)
      let H₁ := H.filter fun U => i ∈ U.biUnion f
      have hhit : ∀ U ∈ H₁, ∃ B ∈ K, Closed R U B := by
        intro U hU
        obtain ⟨hU,hu⟩ := mem_filter.mp hU
        obtain ⟨u,hu,hfi⟩ := mem_biUnion.mp hu
        obtain ⟨B,hB,hc,hbu⟩ := (hH U hU).1.pick hsym hu
        exact ⟨B,mem_filter.mpr ⟨hB,mem_biUnion.mpr ⟨u,hbu,hfi⟩⟩,hc⟩
      have hterm (B) (hB : B ∈ K) :
          wt w B * ∑ U ∈ residual R H₁ B, wt w U ≤ raised w f q B * q ^ A.card := by
        obtain ⟨hB,hib⟩ := mem_filter.mp hB
        have hstep : ∀ U ∈ residual R H₁ B,
            Remnant R G U ∧ U.card ≤ n ∧ Attached f (insert i A ∪ B.biUnion f) U := by
          intro U hU
          obtain ⟨S,hS,hc,rfl⟩ := mem_residual R hU
          obtain ⟨hs,hn,ha⟩ := hH S (mem_filter.mp hS).1
          refine ⟨hs.remove hsym hc,?_,ha.remove B⟩
          have := card_pos.mpr (block_nonempty hB)
          have := card_sdiff_add_card_eq_card hc.1
          omega
        have he : insert i A ∪ B.biUnion f = B.biUnion f ∪ A := by
          ext j
          simp only [mem_union,mem_insert]
          by_cases hj : j = i
          · subst j; simp [hib]
          · simp [hj,or_comm]
        rw [raised,mul_assoc,← pow_add]
        refine mul_le_mul_of_nonneg_left ((ih _ _ hstep).trans ?_) (wt_nonneg w hw B)
        rw [he]
        exact pow_le_pow_right₀ hq (card_union_le _ _)
      have hyes : ∑ U ∈ H₁, wt w U ≤ (q - 1) * q ^ A.card := by
        refine (peel w R hw H₁ K hhit).trans ((sum_le_sum hterm).trans ?_)
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hload i) (pow_nonneg (zero_le_one.trans hq) _)
      have hno : ∑ U ∈ H.filter (fun U => i ∉ U.biUnion f), wt w U ≤ q ^ A.card := by
        refine ihA _ fun U hU => ?_
        obtain ⟨hU,hiU⟩ := mem_filter.mp hU
        obtain ⟨hs,hn,ha⟩ := hH U hU
        exact ⟨hs,hn,ha.drop hiU⟩
      rw [← sum_filter_add_sum_filter_not H (fun U => i ∈ U.biUnion f),card_insert_of_notMem hi]
      exact (add_le_add hyes hno).trans_eq (by ring)

/-- Sum all allowed completions of a marked block. The estimate
retains its actual sites, including shared time sites. -/
theorem marked_sum (hsym : ∀ u v, R u v → R v u) (hw : ∀ u, 0 ≤ w u)
    (hq : 1 ≤ q) (hload : AtSites w f R G q)
    (n : ℕ) (H K : Finset (Finset α))
    (hH : ∀ U ∈ H, Remnant R G U ∧ U.card ≤ n ∧ Joined f U)
    (hK : ∀ U ∈ H, ∃ B ∈ K, Closed R U B ∧ B.Nonempty) :
    ∑ U ∈ H, wt w U ≤ ∑ B ∈ K, raised w f q B := by
  let K' := K.filter Finset.Nonempty
  have hp : ∀ U ∈ H, ∃ B ∈ K', Closed R U B := by
    intro U hU
    obtain ⟨B,hB,hc,hn⟩ := hK U hU
    exact ⟨B,mem_filter.mpr ⟨hB,hn⟩,hc⟩
  refine (peel w R hw H K' hp).trans (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (show K' ⊆ K from filter_subset _ _)
      (f := raised w f q) (fun B _ _ => mul_nonneg (wt_nonneg w hw _)
        (pow_nonneg (zero_le_one.trans hq) _))))
  refine sum_le_sum fun B hB => mul_le_mul_of_nonneg_left ?_ (wt_nonneg w hw B)
  refine attached_sum w f R G q hsym hw hq hload n _ _ fun U hU => ?_
  obtain ⟨S,hS,hc,rfl⟩ := mem_residual R hU
  obtain ⟨hs,hn,ha⟩ := hH S hS
  exact ⟨hs.remove hsym hc,(card_le_card sdiff_subset).trans hn,
    ha.remove hc.1 (mem_filter.mp hB).2⟩

end Sums
end CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Cluster
end
