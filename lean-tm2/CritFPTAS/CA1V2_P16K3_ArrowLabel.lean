import CritFPTAS.CA1V2_P16K3_ArrowProjectWire

/-!
# Finite labels for the time diagram

Each pre-wiring row is charged once at its own pivot and slot. The
receiving declaration, witness and address are absent from the label
and are determined by the two-slot wiring menu. A constant stretch
length in the mode vector gives the separate gap field of the projection.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest P7K
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

variable {d t k : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

abbrev WireLabel (d t : ℕ) := Fin t × Fin d × D4.Inc d

def labelMenu (L : Plan d) (x : Instc d) (w : Word d x.t) : Finset (WireLabel d x.t) :=
  (univ : Finset (Fin x.t)).biUnion fun j =>
    (univ : Finset (Fin d)).biUnion fun s =>
      (D4.atSlot L x w j.val j.val none s).toFinset.image (fun q => (j,s,q))

theorem mem_labelMenu (l : WireLabel d x.t) :
    l ∈ labelMenu L x w ↔ l.2.2 ∈ D4.atSlot L x w l.1.val l.1.val none l.2.1 := by
  constructor
  · intro hl
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hl
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hj
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
    exact List.mem_toFinset.mp hq
  · intro h
    exact mem_biUnion.mpr ⟨l.1,mem_univ _,mem_biUnion.mpr
      ⟨l.2.1,mem_univ _,mem_image.mpr ⟨l.2.2,List.mem_toFinset.mpr h,rfl⟩⟩⟩

def Labels (u : CanonPart d t) (l : WireLabel d t) : Prop :=
  (node u).1 = l.1.val ∧ u.core.recd.base.tslot = l.2.1 ∧
    ∀ q, Terminal u.core.recd q → S2w.unw q = l.2.2

theorem Context.label (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : Context L p x w c) (ho : isOpt L p x c)
    (hs : ∀ I ∈ c, EmptySource L p x I)
    {u : CanonPart d x.t} (hu : u ∈ records L p c) :
    ∃ l ∈ labelMenu L x w, Labels u l := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨q,hq,hq'⟩ := hc.unique_terminal ho hI
  obtain ⟨B,idx,hi⟩ := hs I hI
  obtain ⟨v,ht,hcd,-⟩ := hc.profile_data ho hI
  rw [hi,S3w.restrict_terminal] at ht
  have hj : I.recd.base.tmark < x.t :=
    (empty_single_cd_pivots hd L p x hr hg idx.property.1 idx.property.2 ht hcd).2.1
  exact ⟨(⟨_,hj⟩,I.recd.base.tslot,S2w.unw q),
    (mem_labelMenu _).mpr (hc.unw_atSlot ho hu hq),rfl,rfl,
    fun _ hq'' => congrArg S2w.unw (hq' _ hq'')⟩

theorem label_exists (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Context L p x w c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L p x I)
    (hne : (G.biUnion id).Nonempty) :
    ∃ lab : CanonPart d x.t → ↥(labelMenu L x w),
      ∀ u ∈ G.biUnion id, Labels u (lab u).val := by
  have hh (u : CanonPart d x.t) (hu : u ∈ G.biUnion id) :
      ∃ l : ↥(labelMenu L x w), Labels u l.val := by
    obtain ⟨B,hB,hu⟩ := mem_biUnion.mp hu
    obtain ⟨c,hc,ho,hb,_,hs⟩ := hG B hB
    obtain ⟨l,hl,he⟩ := hc.label hd hr hg ho hs (hb.1 hu)
    exact ⟨⟨l,hl⟩,he⟩
  obtain ⟨u,hu⟩ := hne
  obtain ⟨l,_⟩ := hh u hu
  refine ⟨fun u => if h : u ∈ G.biUnion id then (hh u h).choose else l,?_⟩
  intro y hy
  simp only [dif_pos hy]
  exact (hh y hy).choose_spec

theorem label_at_pivot (j : Fin x.t) (f : WireLabel d x.t → ℝ) :
    ∑ l ∈ (labelMenu L x w).filter (fun l => l.1 = j), f l =
      ∑ s, ∑ q ∈ (D4.atSlot L x w j.val j.val none s).toFinset, f (j,s,q) := by
  let T := (labelMenu L x w).filter (fun l => l.1 = j)
  rw [← sum_fiberwise T (fun l => l.2.1) f]
  refine sum_congr rfl fun s _ => ?_
  symm
  apply sum_bij (fun q _ => (j,s,q))
  · intro q hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_labelMenu _).mpr (List.mem_toFinset.mp hq),rfl⟩,rfl⟩
  · exact fun _ _ _ _ he => congrArg (fun l : WireLabel d x.t => l.2.2) he
  · rintro ⟨j',s',q⟩ hl
    obtain ⟨h1,rfl⟩ := mem_filter.mp hl
    obtain ⟨h2,rfl⟩ := mem_filter.mp h1
    exact ⟨q,List.mem_toFinset.mpr ((mem_labelMenu _).mp h2),rfl⟩
  · exact fun _ _ => rfl

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
