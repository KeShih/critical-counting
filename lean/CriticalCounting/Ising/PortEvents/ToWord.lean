import CriticalCounting.Ising.PortEvents.FromWord
/-!
# Canonical oriented words for the subcubic residual expansion

The inverse begins with Tail.Orient's actual traversal `rootT`; it is reversed only if
its two outgoing root darts are in the wrong rank order. An exact two-incidence
argument then implies uniqueness as a list, before inserting ordered slot data.

Integration notes (review). See `FromWord.lean`: `edges` and `chosen` are mutually inverse between forward `IsOCyc` words and `(X).polymersThrough x U` (subcubic, loopless `X`, injective rank). The sum identity is assembled downstream (`PolymerSums.lean`).

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-toword (sha256 42162c3d...); rechecked here.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Finset
namespace CriticalCounting.Ising.PortEvents.Polymer
open CriticalCounting.Ising.Proposal WeightedMultigraph WalkNorm FiniteTape

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  {U : Finset (V × Fin Δ)} {x : V × Fin Δ} {c : List (XDart V E Δ)}
local notation "X" => H.expand Δ pf ps

variable {C : Finset (XEdge V E Δ)}

private theorem traversal {a : XDart V E Δ} {ds : List (XDart V E Δ)}
    (h : (X).DChain a ds) (hz : (X).EndsAt a ds x) :
    (a :: ds).IsChain (Link H pf ps) ∧
    dartHead X ((a :: ds).getLast (List.cons_ne_nil _ _)) = x ∧
    (a :: ds).map (dartHead X) = (X).dslots ds ++ [x] := by
  induction ds generalizing a with
  | nil =>
    rw [EndsAt] at hz
    exact ⟨List.isChain_singleton _, hz, by simp [dslots, hz]⟩
  | cons b bs ih =>
    rw [DChain] at h
    rw [EndsAt] at hz
    obtain ⟨hc, he, hm⟩ := ih h.2.2 hz
    refine ⟨List.isChain_cons_cons.mpr ⟨⟨h.1, ?_⟩, hc⟩, ?_, ?_⟩
    · intro hb
      have hfst := congrArg Prod.fst hb
      exact h.2.1 (hfst.trans (WeightedMultigraph.rev_fst a))
    · rw [List.getLast_cons (List.cons_ne_nil b bs)]
      exact he
    · rw [List.map_cons, hm, dslots_cons, List.cons_append, h.1]

theorem root_word (hdeg : ∀ v, (X).degree v ≤ 3) (hl : (X).IsLoopless)
    (hC : C ∈ (X).polymersThrough x U) :
    IsOCyc H pf ps U x ((X).rootT x C) ∧ edges ((X).rootT x C) = C := by
  obtain ⟨hi, he, hc⟩ := mem_polymersThrough.mp hC
  obtain ⟨a, ha, hx, ht⟩ := rootT_spec (H := X) hc.1
  obtain ⟨ds, hd, hne, hchain, hz, hn, hs, hnd, hslots⟩ :=
    cycD_props hdeg hl he ha (by rw [hx]; exact hc)
  rw [hd] at hn hs
  rw [hx] at hz hslots
  rw [ht, hd]
  obtain ⟨hh, hlast, hmap⟩ := traversal H pf ps hchain hz
  have heq : edges (a :: ds) = C := hs
  refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩, heq⟩
  · intro d hmem
    have hem : d.1 ∈ C := heq ▸ edge_mem hmem
    have hsub := subset_inside_iff.mp hi
    exact ⟨hsub (mem_support.mpr ⟨_, hem, (X).inc_tail d⟩),
      hsub (mem_support.mpr ⟨_, hem, (X).inc_head d⟩)⟩
  · apply (Cycle.chain_ne_nil _ (List.cons_ne_nil a ds)).mpr
    refine List.isChain_cons_cons.mpr ⟨⟨hx.trans hlast.symm, ?_⟩, hh⟩
    intro har
    rw [List.map_cons, List.nodup_cons] at hn
    have hlastmem : (a :: ds).getLast (List.cons_ne_nil _ _) ∈ ds := by
      rw [List.getLast_cons hne]
      exact List.getLast_mem hne
    exact hn.1 (List.mem_map.mpr ⟨_, hlastmem, (congrArg Prod.fst har).symm⟩)
  · intro f hf
    have hfl := Option.some.inj
      ((List.getLast?_eq_some_getLast (List.cons_ne_nil a ds)).symm.trans hf)
    rw [← hfl]
    exact hlast
  · rw [hmap]
    refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
    intro v hv w hw hvw
    have hvx : v = x := hvw.trans (List.mem_singleton.mp hw)
    have hv' := List.mem_toFinset.mpr hv
    rw [hslots] at hv'
    exact (mem_erase.mp hv').1 hvx

theorem edges_reverse (ds : List (XDart V E Δ)) : edges (revW ds) = edges ds := by
  ext e
  rw [mem_edges, mem_edges]
  simp only [revW, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨d, ⟨f, hf, rfl⟩, he⟩
    exact ⟨f, hf, he⟩
  · rintro ⟨f, hf, he⟩
    exact ⟨rev f, ⟨f, hf, rfl⟩, he⟩

variable (rank : XDart V E Δ → ℕ)

open Classical in
/-- This inverse depends on the root and the edge set, not the residual or the blockers. -/
def chosen (y : V × Fin Δ) (F : Finset (XEdge V E Δ)) : List (XDart V E Δ) :=
  if Forward rank ((X).rootT y F) then (X).rootT y F else revW ((X).rootT y F)

theorem chosen_spec (hdeg : ∀ v, (X).degree v ≤ 3) (hl : (X).IsLoopless)
    (hr : Function.Injective rank) (hC : C ∈ (X).polymersThrough x U) :
    IsOCyc H pf ps U x (chosen H pf ps rank x C) ∧
    Forward rank (chosen H pf ps rank x C) ∧ edges (chosen H pf ps rank x C) = C := by
  obtain ⟨hc, he⟩ := root_word H pf ps hdeg hl hC
  unfold chosen
  split_ifs with h
  · exact ⟨hc, h, he⟩
  · exact ⟨hc.reverse, (forward_reverse H pf ps U x rank hr hc).mpr h,
      (edges_reverse _).trans he⟩

/-- A genuine root-dependent order, unrelated to any sorting of the vertex support. -/
def ordered (y : V × Fin Δ) (F : Finset (XEdge V E Δ)) : List (V × Fin Δ) :=
  slots H pf ps (chosen H pf ps rank y F)

theorem admissible (hdeg : ∀ v, (X).degree v ≤ 3) (hl : (X).IsLoopless)
    (hr : Function.Injective rank) : (X).IsOrientation (ordered H pf ps rank) := by
  intro y F he hc
  have hF : F ∈ (X).polymersThrough y univ :=
    mem_polymersThrough.mpr ⟨subset_inside_iff.mpr (subset_univ _), he, hc⟩
  obtain ⟨hw, _, hed⟩ := chosen_spec H pf ps rank hdeg hl hr hF
  unfold ordered
  rw [(slot_spec H pf ps hw).2.2, hed]

variable {U' : Finset (V × Fin Δ)} {b : List (XDart V E Δ)}

private theorem chain_agree {α : Type*} {R S : α → α → Prop}
    (huni : ∀ a f g, R a f → S a g → f = g)
    {a : α} {l k : List α}
    (hc : (a :: l).IsChain R) (hd : (a :: k).IsChain S)
    (hlen : l.length = k.length) : a :: l = a :: k := by
  induction l generalizing a k with
  | nil =>
    have hk : k = [] := List.eq_nil_of_length_eq_zero hlen.symm
    rw [hk]
  | cons f fs ih =>
    cases k with
    | nil => simp at hlen
    | cons g gs =>
      rw [List.isChain_cons_cons] at hc hd
      have hfg := huni a f g hc.1 hd.1
      subst g
      exact congrArg (List.cons a) (ih hc.2 hd.2 (Nat.succ.inj hlen))

/-- With two incident edges at a visited port, every interior continuation is forced.
No global degree bound is needed in this direction. -/
theorem same_start (hl : (X).IsLoopless)
    (hc : IsOCyc H pf ps U x c) (hb : IsOCyc H pf ps U' x b)
    (he : edges c = edges b) (hfirst : c.head hc.ne_nil = b.head hb.ne_nil) : c = b := by
  let R := fun a f => a ∈ c ∧ f ∈ c ∧ Link H pf ps a f
  let S := fun a g => g ∈ b ∧ Link H pf ps a g
  have hrc : c.IsChain R := hc.chain'.imp_of_mem_imp fun _ _ ha hf h => ⟨ha, hf, h⟩
  have hsb : b.IsChain S := hb.chain'.imp_of_mem_imp fun _ _ _ hg h => ⟨hg, h⟩
  have huni : ∀ a f g, R a f → S a g → f = g := by
    rintro a f g ⟨ha, hf, h⟩ ⟨hg, h'⟩
    have ht : dartTail X f = dartTail X g := h.1.trans h'.1.symm
    have hi : g.1 ∈ (edges c).filter ((X).Inc (dartTail X f)) :=
      mem_filter.mpr ⟨he.symm ▸ edge_mem hg, by rw [ht]; exact (X).inc_tail g⟩
    rw [incident_pair H pf ps hc ha hf h, mem_insert, mem_singleton] at hi
    have hgf := hi.resolve_left (link_ne H pf ps hl h').symm
    exact (X).eq_of_fst_eq_of_tail_eq hl hgf.symm ht
  have hlen : c.length = b.length := by
    rw [← edges_card H pf ps hc, ← edges_card H pf ps hb, he]
  obtain ⟨f, fs, rfl⟩ := List.exists_cons_of_ne_nil hc.ne_nil
  obtain ⟨g, gs, rfl⟩ := List.exists_cons_of_ne_nil hb.ne_nil
  change f = g at hfirst
  subst g
  exact chain_agree huni hrc hsb (Nat.succ.inj hlen)

/-- The only possible launches are the first dart and the reversed last dart. -/
theorem launch (hl : (X).IsLoopless)
    (hc : IsOCyc H pf ps U x c) (hb : IsOCyc H pf ps U' x b)
    (he : edges c = edges b) :
    b.head hb.ne_nil = c.head hc.ne_nil ∨ b.head hb.ne_nil = rev (c.getLast hc.ne_nil) := by
  have hi : (b.head hb.ne_nil).1 ∈
      (edges c).filter ((X).Inc (dartTail X (c.head hc.ne_nil))) := by
    refine mem_filter.mpr ⟨he.symm ▸ edge_mem (List.head_mem hb.ne_nil), ?_⟩
    rw [hc.tail_head.trans hb.tail_head.symm]
    exact (X).inc_tail _
  rw [incident_pair H pf ps hc (List.getLast_mem hc.ne_nil) (List.head_mem hc.ne_nil)
    hc.link_last_first, mem_insert, mem_singleton] at hi
  rcases hi with h | h
  · right
    apply (X).eq_of_fst_eq_of_tail_eq hl (g := rev (c.getLast hc.ne_nil)) h
    rw [WeightedMultigraph.dartTail_rev, hb.tail_head, hc.head_getLast]
  · left
    exact (X).eq_of_fst_eq_of_tail_eq hl h (hb.tail_head.trans hc.tail_head.symm)

theorem forward_unique (hl : (X).IsLoopless)
    (hc : IsOCyc H pf ps U x c) (hb : IsOCyc H pf ps U' x b)
    (fc : Forward rank c) (fb : Forward rank b) (he : edges c = edges b) : c = b := by
  rcases launch H pf ps hl hc hb he with h | h
  · exact same_start H pf ps hl hc hb he h.symm
  rcases launch H pf ps hl hb hc he.symm with h' | h'
  · exact same_start H pf ps hl hc hb he h'
  simp only [Forward, List.head?_eq_some_head hc.ne_nil,
    List.getLast?_eq_some_getLast hc.ne_nil] at fc
  simp only [Forward, List.head?_eq_some_head hb.ne_nil,
    List.getLast?_eq_some_getLast hb.ne_nil] at fb
  rw [h'] at fc
  rw [h] at fb
  exact (lt_asymm fc fb).elim

/-- Left inverse on forward words, with equality of lists, not just head sets. -/
theorem chosen_edges (hdeg : ∀ v, (X).degree v ≤ 3) (hl : (X).IsLoopless)
    (hr : Function.Injective rank) (hc : IsOCyc H pf ps U x c) (fc : Forward rank c) :
    chosen H pf ps rank x (edges c) = c := by
  obtain ⟨hw, fw, he⟩ := chosen_spec H pf ps rank hdeg hl hr (mem_polymer H pf ps hl hc)
  exact forward_unique H pf ps rank hl hw hc fw fc he

theorem ordered_edges (hdeg : ∀ v, (X).degree v ≤ 3) (hl : (X).IsLoopless)
    (hr : Function.Injective rank) (hc : IsOCyc H pf ps U x c) (fc : Forward rank c) :
    ordered H pf ps rank x (edges c) = slots H pf ps c := by
  rw [ordered, chosen_edges H pf ps rank hdeg hl hr hc fc]

end CriticalCounting.Ising.PortEvents.Polymer

