import DegreeFree.Ising.Slots
import DegreeFree.Row

/-!
A static order serves every set of frozen edges. Restricting it to the
active labels realizes exactly the row of the potential calculation.
-/

namespace CriticalCounting.Threshold.Spin.Layout.Fits
open Finset Slot

variable {V E : Type} [DecidableEq V] [DecidableEq E] {d : ℕ}
    {edge : E → V × V} {L : Layout E d} (h : L.Fits edge)
    {a b : Slot E} {A : Finset E} {i j : Fin d}

def active (A : Finset E) : Option (Slot E) → Option E
  | none => none
  | some b => if b.1 ∈ A then some b.1 else none

def order (a : Slot E) (A : Finset E) (ha : a.1 ∉ A) : Order (star A edge (site edge a)) d where
  pos e := h.pos a (atSite edge (site edge a) e)
  read i k := if hk : k < d then active A (L.scan a i ⟨k,hk⟩) else none
  find := by
    intro i k e
    split
    next hk =>
      let j : Fin d := ⟨k,hk⟩
      constructor
      · cases hs : L.scan a i ⟨k,hk⟩ with
        | none => simp [active]
        | some b =>
          have hb := (h.read _ _ _ _).mp hs
          rw [active]
          split
          next he =>
            intro hx
            have := Option.some.inj hx
            subst e
            have hi := (ends edge b).incident
            rw [hb.2.1] at hi
            refine ⟨mem_filter.mpr ⟨he,hi⟩, ?_⟩
            have hy : atSite edge (site edge a) b.1 = b := by
              rw [← hb.2.1, at_unique (h.simple _)]
            rw [hy,hb.2.2]
          next => simp
      · rintro ⟨he,hp⟩
        obtain ⟨he,hv⟩ := mem_filter.mp he
        have hn : atSite edge (site edge a) e ≠ a := by
          intro hx
          have hh := congrArg Prod.fst hx
          change e = a.1 at hh
          exact ha (hh ▸ he)
        have hm := (h.read a i j _).mpr ⟨hn,at_correct hv,Fin.ext hp⟩
        change active A (L.scan a i j) = some e
        rw [hm]
        simp [active,he]
    next hk => simp [show (h.pos a (atSite edge (site edge a) e) i).val ≠ k by omega]

variable (ha : a.1 ∉ A)

theorem lookup (i j : Fin d) :
    (h.order a A ha).read i j.val = active A (L.scan a i j) := by
  simp [order,j.isLt]

theorem occurs (hs : L.scan a i j = some b) (hb : b.1 ∈ A) :
    (h.order a A ha).read i j.val = some b.1 := by rw [h.lookup ha,hs]; simp [active,hb]

theorem missing (hs : L.scan a i j = some b) (hb : b.1 ∉ A) :
    (h.order a A ha).read i j.val = none := by rw [h.lookup ha,hs]; simp [active,hb]

theorem omitted (hs : L.scan a i j = none) :
    (h.order a A ha).read i j.val = none := by rw [h.lookup ha,hs]; rfl

theorem graph_here (hs : L.scan a i j = some b) :
    b.1 ∈ (h.order a A ha).graph i j.val ↔ b.1 ∈ A := by
  refine ⟨fun he => (h.order a A ha).graph_subset _ _ he, fun he => ?_⟩
  rw [((h.order a A ha).graph_removed (h.occurs ha hs he)).2]
  exact mem_insert_self _ _

theorem graph_freeze (hs : L.scan a i j = some b) :
    (h.order a A ha).graph i (j.val+1) = ((h.order a A ha).graph i j.val).erase b.1 := by
  by_cases hb : b.1 ∈ A
  · obtain ⟨hn,he⟩ := (h.order a A ha).graph_removed (h.occurs ha hs hb)
    rw [he,erase_insert hn]
  · have hn := mt (h.graph_here ha hs).mp hb
    rw [erase_eq_of_notMem hn,(h.order a A ha).graph_fixed (h.missing ha hs hb)]

theorem frozen_mark (i : Fin d) (k : ℕ) (hk : k ≤ d) (hb : b ∈ L.marks a i k) :
    b.1 ∉ (h.order a A ha).graph i k := by
  intro hm
  have he := (h.order a A ha).graph_subset i k hm
  obtain ⟨hs,hp⟩ := ((h.mem_marks _ _ _ _ hk).mp hb).resolve_left
    (fun h' => ha (h' ▸ he))
  have hi := (ends edge b).incident
  rw [hs] at hi
  have hs' : b.1 ∈ star A edge (site edge a) := mem_filter.mpr ⟨he,hi⟩
  rcases mem_union.mp hm with hh|hh
  · have hx := ((h.order a A ha).mem.mp hh).2
    change k ≤ (h.pos a (atSite edge (site edge a) b.1) i).val at hx
    have hy : atSite edge (site edge a) b.1 = b := by rw [← hs, at_unique (h.simple _)]
    rw [hy] at hx
    exact hp.not_ge hx
  · exact (mem_sdiff.mp hh).2 hs'

theorem graph_isolated (i : Fin d) : Isolated ((h.order a A ha).graph i d) edge (site edge a) := by
  rw [Order.graph,Order.last,empty_union]
  exact erase_star _ _ _

theorem fresh_active (hs : L.scan a i j = some b) (hb : b.1 ∈ A) :
    b.1 ∉ (h.order a A ha).graph i (j.val+1) ∧
    (h.order a A ha).graph i j.val = insert b.1 ((h.order a A ha).graph i (j.val+1)) :=
  (h.order a A ha).graph_removed (h.occurs ha hs hb)

include h in
theorem across_ends (hs : L.scan a i j = some b) :
    Ends (edge b.1) (site edge a) (site edge (opp b)) := by
  rw [← (h.real hs).2.1]
  exact ends _ _

variable [Fintype V] {t : E → ℝ}
theorem signed_real (hs : L.scan a i j = some b) (hb : b.1 ∈ A) :
    (h.order a A ha).signed t i j.val =
    t b.1 * corr ((h.order a A ha).graph i (j.val+1)) edge t
      (site edge a,site edge (opp b)) := by
  rw [Order.signed,h.occurs ha hs hb]
  simp only [(h.across_ends hs).other_eq]

theorem exit_real (hs : L.scan a i j = some b) (hb : b.1 ∈ A) :
    (h.order a A ha).exitMass i j.val =
      B ((h.order a A ha).graph i (j.val+1)) edge d (site edge (opp b)) 0 := by
  rw [Order.exitMass,h.occurs ha hs hb]
  simp only [(h.across_ends hs).other_eq]

end CriticalCounting.Threshold.Spin.Layout.Fits
