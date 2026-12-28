import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Clusters
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A functional graph on a linked cluster has exactly one periodic orbit. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {α : Type} [DecidableEq α] {R : α → α → Prop} {B : Finset α}

theorem orbit_meets (hl : Cluster.Linked R B) (π : B → B)
    (hedge : ∀ u v : B, R u v → π u = v ∨ π v = u)
    (r : B) (hr : r ∈ periodicPts π) (v : B) : ∃ n, π^[n] v = r := by
  let S := B.filter fun b => ∃ u : B, u.val = b ∧ ∃ n, π^[n] u = r
  have hS : Cluster.Closed R B S := by
    refine ⟨filter_subset _ _,fun u hu y hy h => ?_⟩
    obtain ⟨x,rfl,n,hn⟩ := (mem_filter.mp hu).2
    let z : B := ⟨y,hy⟩
    refine mem_filter.mpr ⟨hy,z,rfl,?_⟩
    rcases hedge x z h with he|he
    · rw [← he]
      cases n with
      | zero =>
        obtain ⟨k,hk,hk'⟩ := mem_periodicPts.mp hr
        refine ⟨k-1,?_⟩
        change x = r at hn
        rw [hn,← iterate_succ_apply,show (k-1).succ = k by omega]
        exact hk'.eq
      | succ k => exact ⟨k,hn⟩
    · exact ⟨n+1,by rw [iterate_succ_apply,he,hn]⟩
  have hne : S.Nonempty := ⟨r,mem_filter.mpr ⟨r.property,r,rfl,0,rfl⟩⟩
  have hv : v.val ∈ S := (hl.2 S hS hne).symm ▸ v.property
  obtain ⟨u,hu,n,h⟩ := (mem_filter.mp hv).2
  exact ⟨n,by rw [← show u = v from Subtype.ext hu]; exact h⟩

theorem single_orbit (hl : Cluster.Linked R B) (π : B → B)
    (hedge : ∀ u v : B, R u v → π u = v ∨ π v = u) :
    ∃ p, 0 < p ∧ ∃ cyc : Fin p ↪ B,
      (∀ i, π (cyc i) = cyc (finRotate p i)) ∧
      (∀ v, v ∈ periodicPts π ↔ ∃ i, cyc i = v) ∧
      (∀ v i, ∃ n, π^[n] v = cyc i) := by
  obtain ⟨x,hx⟩ := hl.1
  let y : B := ⟨x,hx⟩
  obtain ⟨r,hr⟩ : ∃ r, r ∈ periodicPts π := by
    have hp (i j : ℕ) (h : i < j) (he : π^[i] y = π^[j] y) :
        π^[i] y ∈ periodicPts π := by
      refine mk_mem_periodicPts (n := j-i) (by omega) ?_
      show π^[j-i] (π^[i] y) = π^[i] y
      rw [← iterate_add_apply,Nat.sub_add_cancel h.le,he]
    obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => π^[i] y)
    rcases Nat.lt_or_gt_of_ne hij with h|h
    · exact ⟨_,hp i j h he⟩
    · exact ⟨_,hp j i h he.symm⟩
  let p := minimalPeriod π r
  have hpos : 0 < p := minimalPeriod_pos_of_mem_periodicPts hr
  have hper (k : ℕ) : π^[k] r ∈ periodicPts π :=
    mk_mem_periodicPts hpos ((isPeriodicPt_minimalPeriod π r).apply_iterate k)
  let cyc : Fin p ↪ B := ⟨fun k => π^[k.val] r,fun i j e =>
    Fin.ext (iterate_injOn_Iio_minimalPeriod (f := π) (x := r) i.isLt j.isLt e)⟩
  have hmod (k : ℕ) : π^[k % p] r = π^[k] r := iterate_mod_minimalPeriod_eq
  refine ⟨p,hpos,cyc,?_,?_,fun v i => orbit_meets hl π hedge _ (hper i.val) v⟩
  · intro i
    have he (p : ℕ) (hp : 0 < p) (k : Fin p) :
        (finRotate p k).val = (k.val + 1) % p := by
      obtain ⟨p,rfl⟩ : ∃ n, p = n+1 := ⟨p-1,by omega⟩
      rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.add_mod_mod]
    show π (π^[i.val] r) = π^[(finRotate p i).val] r
    rw [he p hpos,hmod,iterate_succ_apply']
  · intro v
    constructor
    · intro hv
      obtain ⟨n,hn⟩ := orbit_meets hl π hedge v hv r
      exact ⟨⟨n%p,Nat.mod_lt _ hpos⟩,(hmod n).trans hn⟩
    · rintro ⟨i,rfl⟩
      exact hper i.val

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
