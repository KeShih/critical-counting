import CritFPTAS.CA1V2_P16K3_ArrowForest
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A marked orbit with all branches summed

Follow the successor from the marked vertex to the first repetition.
The successor index at the last vertex specifies the start of the cycle.
All remaining vertices enter this orbit. Summing them does not change the
order of the path or the cycle.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
open Finset Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

def step {n : ℕ} (r i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val < n then ⟨i.val+1,by omega⟩ else r

variable {β : Type*}

def ReachesCycle (π : β → β) : Prop :=
  ∀ y ∈ periodicPts π, ∀ z, ∃ j, π^[j] z = y

structure Orbit (π : β → β) {n : ℕ} (r : Fin (n+1)) (u : Fin (n+1) → β) : Prop where
  inj : Injective u
  next : ∀ i, π (u i) = u (step r i)
  per : ∀ i, u i ∈ periodicPts π ↔ r ≤ i

theorem first_repeat [Finite β] {π : β → β} (hr : ReachesCycle π) (x : β) :
    ∃ n : ℕ, ∃ r : Fin (n+1), ∃ u : Fin (n+1) → β, Orbit π r u ∧ u 0 = x := by
  let f (i : ℕ) := π^[i] x
  have he : ∃ n : ℕ, ∃ j ≤ n, f (n+1) = f j := by
    obtain ⟨i,j,hij,h⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases Nat.lt_or_gt_of_ne hij with h'|h'
    · exact ⟨j-1,i,by omega,by rw [show j-1+1 = j by omega,h]⟩
    · exact ⟨i-1,j,by omega,by rw [show i-1+1 = i by omega,h]⟩
  let n := Nat.find he
  obtain ⟨j,hj,hj'⟩ := Nat.find_spec he
  change j ≤ n at hj
  change f (n+1) = f j at hj'
  let r : Fin (n+1) := ⟨j,by omega⟩
  let u (i : Fin (n+1)) := f i.val
  have hlt (i k : Fin (n+1)) (h : i.val < k.val) (heq : u i = u k) : False := by
    have hmin : n ≤ k.val - 1 := Nat.find_min' he ⟨i.val,by omega,by
      rw [show k.val-1+1 = k.val by omega]; exact heq.symm⟩
    omega
  have hi : Injective u := by
    intro i k e
    rcases lt_trichotomy i.val k.val with h|h|h
    · exact (hlt i k h e).elim
    · exact Fin.ext h
    · exact (hlt k i h e.symm).elim
  have hs (i : Fin (n+1)) : π (u i) = u (step r i) := by
    have hh : π (f i.val) = f (i.val+1) := (iterate_succ_apply' π _ x).symm
    change π (f i.val) = _
    rw [hh,step]
    split
    · rfl
    · rw [show i.val = n by omega]
      exact hj'
  have hrp : IsPeriodicPt π (n+1-j) (u r) := by
    change π^[n+1-j] (π^[j] x) = π^[j] x
    rw [← iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact hj'
  have ht (a : ℕ) : ∃ i, r ≤ i ∧ π^[a] (u r) = u i := by
    induction a with
    | zero => exact ⟨r,le_rfl,rfl⟩
    | succ a ih =>
      obtain ⟨i,hri,hi'⟩ := ih
      refine ⟨step r i,?_,by rw [iterate_succ_apply',hi',hs]⟩
      unfold step
      split
      · exact hri.trans (show i.val ≤ i.val+1 from Nat.le_succ _)
      · exact le_rfl
  refine ⟨n,r,u,⟨hi,hs,?_⟩,rfl⟩
  intro i
  constructor
  · intro hp
    obtain ⟨a,ha⟩ := hr _ hp (u r)
    obtain ⟨k,hk,hk'⟩ := ht a
    exact (hi (hk'.symm.trans ha)) ▸ hk
  · intro hri
    have hu : π^[i.val-j] (u r) = u i := by
      have hji : j ≤ i.val := hri
      change π^[i.val-j] (π^[j] x) = π^[i.val] x
      rw [← iterate_add_apply,Nat.sub_add_cancel hji]
    rw [← hu]
    exact mk_mem_periodicPts (by omega : 0 < n+1-j) (hrp.apply_iterate _)


variable {α : Type*} [DecidableEq α] {B : Finset α} {n : ℕ}

theorem orbit_attached (R : α → α → Prop) {π : B → B} (hr : ReachesCycle π)
    {r : Fin (n+1)} {u : Fin (n+1) → B} (ho : Orbit π r u)
    (hR : ∀ v : B, v ∉ periodicPts π → R v.val (π v).val) :
    let S := univ.image (fun i => (u i).val)
    Attached R S (B \ S) := by
  intro S
  have per (v : B) (hp : v ∈ periodicPts π) : v.val ∈ S := by
    obtain ⟨a,ha⟩ := hr _ hp (u r)
    have reached (b : ℕ) : ∃ i, π^[b] (u r) = u i := by
      induction b with
      | zero => exact ⟨r,rfl⟩
      | succ b ih =>
        obtain ⟨i,hi⟩ := ih
        exact ⟨step r i,by rw [iterate_succ_apply',hi,ho.next]⟩
    obtain ⟨i,hi⟩ := reached a
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val (hi.symm.trans ha)⟩
  intro T hT hn
  obtain ⟨x,hx⟩ := hn
  let z : B := ⟨x,(mem_sdiff.mp (hT hx)).1⟩
  by_contra noexit
  have stay (b : ℕ) : (π^[b] z).val ∈ T := by
    induction b with
    | zero => exact hx
    | succ b ih =>
      rw [iterate_succ_apply']
      by_contra he
      let v := π^[b] z
      refine noexit ⟨v.val,ih,(π v).val,?_,hR v fun hp =>
        (mem_sdiff.mp (hT ih)).2 (per v hp)⟩
      by_cases h : (π v).val ∈ S
      · exact .inl h
      · exact .inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(π v).property,h⟩,he⟩)
  have hp := (ho.per r).mpr le_rfl
  obtain ⟨b,hb⟩ := hr _ hp z
  have ht := stay b
  rw [hb] at ht
  exact (mem_sdiff.mp (hT ht)).2 (per _ hp)

variable (D : Finset α) (R : α → α → Prop) (w a : α → ℝ)

theorem sum_fibre (H : Finset (Finset α)) (S : Finset α)
    (hw : ∀ x ∈ D, 0 ≤ w x)
    (hload : ∀ y, ∑ x ∈ D.filter (fun x => R x y), w x * Real.exp (a x) ≤ a y)
    (hS : S ⊆ D) (hH : ∀ B ∈ H, B ⊆ D ∧ S ⊆ B ∧ Attached R S (B \ S)) :
    ∑ B ∈ H, ∏ x ∈ B, w x ≤ ∏ x ∈ S, w x * Real.exp (a x) := by
  have hinj : Set.InjOn (fun B : Finset α => B \ S) (↑H : Set (Finset α)) := by
    intro B hB C hC he
    exact (sdiff_union_of_subset (hH B hB).2.1).symm.trans
      ((congrArg (· ∪ S) he).trans (sdiff_union_of_subset (hH C hC).2.1))
  have hrest : ∑ V ∈ H.image (fun B => B \ S), ∏ x ∈ V, w x ≤
      Real.exp (∑ y ∈ S, a y) := by
    apply attached_sum D R w a S _ hw hload
    intro V hV
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hV
    exact ⟨sdiff_subset.trans (hH B hB).1,(hH B hB).2.2⟩
  rw [sum_image hinj] at hrest
  rw [prod_mul_distrib, ← Real.exp_sum, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hrest (prod_nonneg fun x hx => hw x (hS hx)))
  rw [sum_mul]
  refine (sum_congr rfl fun B hB => ?_).le
  exact (prod_sdiff (hH B hB).2.1).symm

variable (mark : α → Prop)
  (Q : (k : ℕ) → Fin (k+1) → (Fin (k+1) → α) → Prop)

def menu (k : ℕ) (r : Fin (k+1)) : Finset (Fin (k+1) → α) :=
  (Fintype.piFinset fun _ : Fin (k+1) => D).filter fun u =>
    Injective u ∧ mark (u 0) ∧ Q k r u

/-- The marked vertex may depend on the whole component, for example
when two vertices are marked and one must be selected off the cycle. -/
theorem sum_chosen (G : Finset (Finset α))
    (hw : ∀ x ∈ D, 0 ≤ w x)
    (hload : ∀ y, ∑ x ∈ D.filter (fun x => R x y), w x * Real.exp (a x) ≤ a y)
    (hD : ∀ B ∈ G, B ⊆ D)
    (hcov : ∀ B ∈ G, ∃ z : B, mark z.val ∧
      ∃ π : B → B, ReachesCycle π ∧
        (∀ v : B, v ∉ periodicPts π → R v.val (π v).val) ∧
        ∀ (k : ℕ) (r : Fin (k+1)) (u : Fin (k+1) → B),
          Orbit π r u → u 0 = z → Q k r (fun i => (u i).val)) :
    ∑ B ∈ G, ∏ x ∈ B, w x ≤
      ∑ k ∈ range D.card, ∑ r : Fin (k+1), ∑ u ∈ menu D mark Q k r,
        ∏ i, w (u i) * Real.exp (a (u i)) := by
  let K := (range D.card).sigma fun k => univ.sigma (menu D mark Q k)
  let S (p : Σ k : ℕ, Σ _ : Fin (k+1), (Fin (k+1) → α)) := univ.image p.2.2
  let F (p : Σ k : ℕ, Σ _ : Fin (k+1), (Fin (k+1) → α)) :=
    G.filter fun B => S p ⊆ B ∧ Attached R (S p) (B \ S p)
  have cover (B : Finset α) (hB : B ∈ G) :
      ∃ p ∈ K, B ∈ F p := by
    obtain ⟨z,hz,π,hr,hR,hQ⟩ := hcov B hB
    obtain ⟨k,r,u,ho,hu⟩ := first_repeat hr z
    have hk : k+1 ≤ B.card := by
      simpa using Fintype.card_le_of_injective _ ho.inj
    have hsub (i : Fin (k+1)) := hD B hB (u i).property
    have hinj : Injective (fun i => (u i).val) := fun i j e => ho.inj (Subtype.ext e)
    refine ⟨⟨k,r,fun i => (u i).val⟩,mem_sigma.mpr
      ⟨mem_range.mpr (hk.trans (card_le_card (hD B hB))),mem_sigma.mpr
      ⟨mem_univ _,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hsub,hinj,?_,hQ k r u ho hu⟩⟩⟩,
      mem_filter.mpr ⟨hB,?_,orbit_attached R hr ho hR⟩⟩
    · change mark (u 0).val
      rw [hu]
      exact hz
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (u i).property
  refine le_trans (b := ∑ p ∈ K, ∑ B ∈ F p, ∏ x ∈ B, w x) ?_ ?_
  · unfold F
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun B hB => ?_
    have hnn := prod_nonneg (s := B) (f := w) fun x hx => hw x (hD B hB hx)
    have hterm (p : Σ k : ℕ, Σ _ : Fin (k+1), (Fin (k+1) → α)) (_ : p ∈ K) :
        0 ≤ if S p ⊆ B ∧ Attached R (S p) (B \ S p) then ∏ x ∈ B, w x else 0 := by
      split <;> [exact hnn; exact le_rfl]
    obtain ⟨p,hp,hpB⟩ := cover B hB
    refine le_trans ?_ (single_le_sum hterm hp)
    rw [if_pos (mem_filter.mp hpB).2]
  · unfold K
    simp_rw [sum_sigma]
    refine sum_le_sum fun k _ => sum_le_sum fun r _ => sum_le_sum fun u hu => ?_
    obtain ⟨hD',hi,-⟩ := mem_filter.mp hu
    have hS : univ.image u ⊆ D := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact Fintype.mem_piFinset.mp hD' i
    have hf := sum_fibre D R w a (F ⟨k,r,u⟩) (univ.image u) hw hload hS fun B hB =>
      ⟨hD B (mem_filter.mp hB).1,(mem_filter.mp hB).2⟩
    rw [prod_image hi.injOn] at hf
    exact hf

/-- Summation over the marked path and cycle, charging each vertex
for all incoming branches once. -/
theorem sum_spines (G : Finset (Finset α))
    (hw : ∀ x ∈ D, 0 ≤ w x)
    (hload : ∀ y, ∑ x ∈ D.filter (fun x => R x y), w x * Real.exp (a x) ≤ a y)
    (hD : ∀ B ∈ G, B ⊆ D)
    (hcov : ∀ B ∈ G, ∀ z : B, mark z.val →
      ∃ π : B → B, ReachesCycle π ∧
        (∀ v : B, v ∉ periodicPts π → R v.val (π v).val) ∧
        ∀ (k : ℕ) (r : Fin (k+1)) (u : Fin (k+1) → B),
          Orbit π r u → u 0 = z → Q k r (fun i => (u i).val)) :
    ∑ B ∈ G.filter (fun B => ∃ z ∈ B, mark z), ∏ x ∈ B, w x ≤
      ∑ k ∈ range D.card, ∑ r : Fin (k+1), ∑ u ∈ menu D mark Q k r,
        ∏ i, w (u i) * Real.exp (a (u i)) := by
  refine sum_chosen D R w a mark Q _ hw hload (fun B hB => hD B (mem_filter.mp hB).1) ?_
  intro B hB
  obtain ⟨hg,z,hz,hm⟩ := mem_filter.mp hB
  exact ⟨⟨z,hz⟩,hm,hcov B hg ⟨z,hz⟩ hm⟩

end CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
