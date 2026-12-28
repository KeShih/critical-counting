import CritFPTAS.CA1V2_P16K3_ReqRolePair
import CritFPTAS.CA1V2_P16K3_ArrowSpine
import CritFPTAS.CA1V2_P16K3_ArrowOrbit

/-! Choose an ordinary vertex outside a short cycle and sum branches
as sets. The spine records a genuine path of clipped roles. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset Function ArrowForest P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {d t : ℕ} {B : Finset (Atom d t)}

structure Follows (π : B → B) : Prop where
  reaches : ReachesCycle π
  next : ∀ x y : B, sends x.val y.val → π x = y
  edge : ∀ x : B, π x ≠ x → sends x.val (π x).val

theorem exists_follows (hl : Cluster.Linked adj B)
    (hf : ∀ x y z : B, sends x.val y.val → sends x.val z.val → y = z) :
    ∃ π : B → B, Follows π := by
  let π (x : B) := if h : ∃ y : B, sends x.val y.val then h.choose else x
  have hn (x y : B) (he : sends x.val y.val) : π x = y := by
    have hh : ∃ z : B, sends x.val z.val := ⟨y,he⟩
    rw [show π x = hh.choose from dif_pos hh]
    exact hf _ _ _ hh.choose_spec he
  refine ⟨π,fun y hy z => Arrow.orbit_meets hl π ?_ y hy z,hn,?_⟩
  · exact fun x y hxy => Or.imp (hn x y) (hn y x) hxy
  · intro x hx
    unfold π at hx ⊢
    split
    · exact Exists.choose_spec ‹_›
    · rename_i h
      exact (hx (dif_neg h)).elim

def partnered (z : B) : Prop := ∃ v : B, z ≠ v ∧ z.val.mark = v.val.mark

theorem select_pair {π : B → B} (hπ : Follows π) (hp : pair B) :
    ∃ z : B, partnered z ∧
      ∀ (k : ℕ) (r : Fin (k+1)) (u : Fin (k+1) → B),
        Orbit π r u → u 0 = z → r = 0 → 2 ≤ k := by
  have short_hit {x y : B} (h : π (π x) = x)
      (hy : ∃ n, π^[n] x = y) (hne : x ≠ y) : π x = y := by
    have ho (n : ℕ) : π^[n] x = x ∨ π^[n] x = π x := by
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [iterate_succ_apply']
        rcases ih with e|e
        · exact Or.inr (congrArg π e)
        · exact Or.inl ((congrArg π e).trans h)
    obtain ⟨n,hn⟩ := hy
    exact ((ho n).resolve_left fun he => hne (he.symm.trans hn)).symm.trans hn

  have short_start {k : ℕ}
      {r : Fin (k+1)} {u : Fin (k+1) → B} (ho : Orbit π r u)
      (hr : r = 0) (hk : k < 2) :
      π (π (u 0)) = u 0 := by
    rw [ho.next,ho.next,hr]
    congr 1
    interval_cases k <;> decide
  obtain ⟨x,hx,y,hy,hd,hm,hno⟩ := hp
  let a : B := ⟨x,hx⟩
  let b : B := ⟨y,hy⟩
  have hab : a ≠ b := fun he => hd (congrArg Subtype.val he)
  by_cases hb : b ∈ periodicPts π
  · refine ⟨a,⟨b,hab,hm⟩,?_⟩
    intro k r u hu hu₀ hr
    by_contra! hk
    have he : π (π a) = a := by simpa only [hu₀] using short_start hu hr hk
    have hg := short_hit he (hπ.reaches b hb a) hab
    have hi : π b = a := by rwa [hg] at he
    apply hno
    change sends a.val b.val ∧ sends b.val a.val
    exact ⟨by simpa only [hg] using hπ.edge a (fun e => hab (e.symm.trans hg)),
      by simpa only [hi] using hπ.edge b (fun e => hab (hi.symm.trans e))⟩
  · refine ⟨b,⟨a,hab.symm,hm.symm⟩,?_⟩
    intro k r u hu hu₀ hr
    exact (hb (hu₀ ▸ (hu.per 0).mpr hr.le)).elim

variable (G : Finset (Finset (Atom d t)))
  (D : Finset (Atom d t)) (R : Atom d t → Atom d t → Prop)
  (w a : Atom d t → ℝ)

def spine (needPair : Prop) (k : ℕ) (r : Fin (k+1)) (u : Fin (k+1) → Atom d t) :=
  ∃ B ∈ G, ∃ π : B → B, Follows π ∧ ∃ v : Fin (k+1) → B,
    Orbit π r v ∧ u = (fun i => (v i).val) ∧
      (needPair → partnered (v 0) ∧ (r = 0 → 2 ≤ k))

theorem sum_pairs
    (hw : ∀ x ∈ D, 0 ≤ w x)
    (hload : ∀ y, ∑ x ∈ D.filter (fun x => R x y), w x * Real.exp (a x) ≤ a y)
    (hD : ∀ B ∈ G, B ⊆ D)
    (hcov : ∀ B ∈ G, ∃ π : B → B, Follows π ∧
      ∀ v : B, v ∉ periodicPts π → R v.val (π v).val) :
    (∑ B ∈ G with pair B, ∏ x ∈ B, w x) ≤
      ∑ k ∈ range D.card, ∑ r : Fin (k+1), ∑ u ∈ menu D (fun _ => True) (spine G True) k r,
        ∏ i, w (u i) * Real.exp (a (u i)) := by
  refine sum_chosen D R w a _ _ _ hw hload (fun B hB => hD B (mem_filter.mp hB).1) ?_
  intro B hB
  obtain ⟨hB',hp⟩ := mem_filter.mp hB
  obtain ⟨π,hπ,hr⟩ := hcov B hB'
  obtain ⟨z,hz,hs⟩ := select_pair hπ hp
  refine ⟨z,True.intro,π,hπ.reaches,hr,?_⟩
  intro k r v ho hv
  exact ⟨B,hB',π,hπ,v,ho,rfl,fun _ => ⟨by rwa [hv], hs k r v ho hv⟩⟩

theorem sum_sites (mark : Atom d t → Prop)
    (hw : ∀ x ∈ D, 0 ≤ w x)
    (hload : ∀ y, ∑ x ∈ D.filter (fun x => R x y), w x * Real.exp (a x) ≤ a y)
    (hD : ∀ B ∈ G, B ⊆ D)
    (hcov : ∀ B ∈ G, ∃ π : B → B, Follows π ∧
      ∀ v : B, v ∉ periodicPts π → R v.val (π v).val) :
    (∑ B ∈ G with (∃ x ∈ B, mark x), ∏ x ∈ B, w x) ≤
      ∑ k ∈ range D.card, ∑ r : Fin (k+1), ∑ u ∈ menu D mark (spine G False) k r,
        ∏ i, w (u i) * Real.exp (a (u i)) := by
  refine sum_spines D R w a mark _ _ hw hload hD ?_
  intro B hB z _
  obtain ⟨π,hπ,hr⟩ := hcov B hB
  exact ⟨π,hπ.reaches,hr,fun _ _ v ho _ => ⟨B,hB,π,hπ,v,ho,rfl,False.elim⟩⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
