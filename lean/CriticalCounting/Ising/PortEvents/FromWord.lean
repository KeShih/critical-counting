import CriticalCounting.Ising.PortEvents.FiniteTape
/-!
# From rooted residual words to the actual subgraph expansion

The graph is the port expansion and edges are the actual multigraph edge identifiers.
This direction neither needs subcubicity nor chooses a preferred orientation. In particular
we do not trade a word for its reversal when assigning child slots.

Integration notes (review). Integration notes (review). These modules give the word/polymer bridge for one rooted cycle on the port expansion X = H.expand Δ pf ps, with polymers (X).polymersThrough x U taken over the port residual U.

FromWord: for every IsOCyc word c, the edges are pairwise distinct (`edge_nodup`). `prod_edges` gives Π_{e∈edges c} t e = Π_{f∈c} t f.1 for any commutative-monoid t, signed values included. `support_eq` and `slot_spec` identify the support and the ordered non-return heads. `clear_iff` turns the static blocks into disjointness. These results need no hypotheses. `edge_even` and `mem_polymer` additionally assume X loopless.

ToWord: assume X is subcubic and loopless and `rank` is injective. Then `chosen` (rootT, reversed if not `Forward`) maps each polymer through x in U to a Forward IsOCyc word with the same edge set (`chosen_spec`), and is a left inverse of `edges` on Forward words (`chosen_edges`, list equality). `forward_unique` needs looplessness only. `ordered` is an admissible `IsOrientation` that agrees with the word's slot order (`ordered_edges`). So `edges`/`chosen` are mutually inverse between {c ∈ OCyc U x | Forward rank c} and (X).polymersThrough x U, and they preserve Π t. Words of length 2 (parallel edges, which arise only from loops of H when endPort is injective) are included.

Not proved here: a packaged Equiv/sum_bij, or the corollary target(plan, blockV = blockE = ∅) = coeff 1 ((X).Bser U x). That corollary needs `degree_expand_le` from hinj and X-looplessness (from H loopless via `expand_isLoopless`, or directly from hinj). Because `plan_target` already restricts to Forward words, it does not need a signed half-sum lemma. The half-sum and the 2-to-1 statement on all of OCyc are needed only for `WalkNorm.rR`; they follow from `forward_reverse`, `IsOCyc.reverse` and `edges_reverse` but are not stated. Also not proved: anything for k ≥ 2 (child batches, masks, counters) and any cost or bit bound.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-fromword (sha256 e3ad2558...); rechecked here.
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

/-- No multiplicity is forgotten on a simple cycle; see `edge_nodup`. -/
def edges (ds : List (XDart V E Δ)) : Finset (XEdge V E Δ) :=
  (ds.map Prod.fst).toFinset

/-- Slot order: every head except the final return to the launch port. -/
def slots (ds : List (XDart V E Δ)) : List (V × Fin Δ) :=
  ds.dropLast.map (dartHead X)

theorem mem_edges {e : XEdge V E Δ} :
    e ∈ edges c ↔ ∃ d ∈ c, d.1 = e := by
  rw [edges, List.mem_toFinset, List.mem_map]

theorem edge_mem {d : XDart V E Δ} (hd : d ∈ c) : d.1 ∈ edges c :=
  mem_edges.mpr ⟨d, hd, rfl⟩

theorem incident_iff (d : XDart V E Δ) (v : V × Fin Δ) :
    (X).Inc v d.1 ↔ dartTail X d = v ∨ dartHead X d = v := by
  rcases (X).fst_snd_of_dart d with h | h
  · rw [Inc, h.1, h.2]
  · rw [Inc, h.1, h.2, or_comm]

theorem support_eq (hc : IsOCyc H pf ps U x c) :
    (X).support (edges c) = (c.map (dartHead X)).toFinset := by
  ext v
  rw [mem_support, List.mem_toFinset]
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨d, hd, rfl⟩ := mem_edges.mp he
    rcases (incident_iff H pf ps d v).mp h with ht | hh
    · exact hc.map_tail_perm.mem_iff.mp (List.mem_map.mpr ⟨d, hd, ht⟩)
    · exact List.mem_map.mpr ⟨d, hd, hh⟩
  · intro hv
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
    exact ⟨_, edge_mem hd, (X).inc_head d⟩

theorem slot_spec (hc : IsOCyc H pf ps U x c) :
    (slots H pf ps c).Nodup ∧ x ∉ slots H pf ps c ∧
      (slots H pf ps c).toFinset = ((X).support (edges c)).erase x := by
  have ht : c.map (dartTail X) = x :: slots H pf ps c := IsOCyc.map_tail H pf ps U hc
  have hn := hc.map_tail_perm.nodup_iff.mpr hc.nodup
  rw [ht, List.nodup_cons] at hn
  refine ⟨hn.2, hn.1, ?_⟩
  rw [support_eq H pf ps hc]
  ext v
  rw [mem_erase, List.mem_toFinset, List.mem_toFinset, ← hc.map_tail_perm.mem_iff,
    ht, List.mem_cons]
  constructor
  · intro hv
    exact ⟨fun he => hn.1 (he ▸ hv), Or.inr hv⟩
  · rintro ⟨hne, h | h⟩
    · exact (hne h).elim
    · exact h

theorem clear_iff (hc : IsOCyc H pf ps U x c)
    (blockV : Finset (V × Fin Δ)) (blockE : Finset (XEdge V E Δ)) :
    (∀ d ∈ c, Clear H pf ps blockV blockE d) ↔
      Disjoint ((X).support (edges c)) blockV ∧ Disjoint (edges c) blockE := by
  rw [disjoint_left, disjoint_left]
  constructor
  · intro h
    constructor
    · intro v hv
      rw [support_eq H pf ps hc, List.mem_toFinset] at hv
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
      exact (h d hd).1
    · intro e he
      obtain ⟨d, hd, rfl⟩ := mem_edges.mp he
      exact (h d hd).2.2
  · rintro ⟨hv, he⟩ d hd
    exact ⟨hv (mem_support.mpr ⟨_, edge_mem hd, (X).inc_head d⟩),
      hv (mem_support.mpr ⟨_, edge_mem hd, (X).inc_tail d⟩), he (edge_mem hd)⟩

private theorem chain_pred {α : Type*} {R : α → α → Prop} {a b : α} {l : List α}
    (hs : (a :: l).IsChain R) (hb : b ∈ l) : ∃ f ∈ a :: l, R f b := by
  induction l generalizing a with
  | nil => simp at hb
  | cons g m ih =>
    rw [List.isChain_cons_cons] at hs
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨a, List.mem_cons_self, hs.1⟩
    · obtain ⟨f, hf, hr⟩ := ih hs.2 hb'
      exact ⟨f, List.mem_cons_of_mem a hf, hr⟩

theorem pred_mem (hc : IsOCyc H pf ps U x c) {g : XDart V E Δ} (hg : g ∈ c) :
    ∃ f ∈ c, Link H pf ps f g := by
  obtain ⟨f, hf, h⟩ := chain_pred hc.chain_getLast hg
  refine ⟨f, ?_, h⟩
  rcases List.mem_cons.mp hf with rfl | hf'
  · exact List.getLast_mem hc.ne_nil
  · exact hf'

theorem edge_nodup (hc : IsOCyc H pf ps U x c) : (c.map Prod.fst).Nodup := by
  refine (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hc.nodup)).mpr ?_
  intro f hf g hg he
  rcases eq_or_eq_rev_of_fst_eq he with h | h
  · exact h.symm
  · obtain ⟨a, ha, hp⟩ := pred_mem H pf ps hc hg
    have haf : a = f := List.inj_on_of_nodup_map hc.nodup ha hf
      (hp.1.symm.trans (by rw [h, WeightedMultigraph.dartTail_rev]))
    exact (hp.2 (by rw [haf, h])).elim

theorem edges_card (hc : IsOCyc H pf ps U x c) : (edges c).card = c.length := by
  rw [edges, List.toFinset_card_of_nodup (edge_nodup H pf ps hc), List.length_map]

theorem prod_edges {M : Type*} [CommMonoid M] (hc : IsOCyc H pf ps U x c)
    (t : XEdge V E Δ → M) :
    (∏ e ∈ edges c, t e) = (c.map (fun f => t f.1)).prod := by
  rw [edges, List.prod_toFinset t (edge_nodup H pf ps hc), List.map_map]
  rfl

theorem link_ne (hl : (X).IsLoopless) {f g : XDart V E Δ} (h : Link H pf ps f g) :
    f.1 ≠ g.1 := by
  intro he
  rcases eq_or_eq_rev_of_fst_eq he with rfl | hg
  · exact (X).tail_ne_head hl _ h.1
  · exact h.2 hg

theorem incident_pair (hc : IsOCyc H pf ps U x c)
    {f g : XDart V E Δ} (hf : f ∈ c) (hg : g ∈ c) (h : Link H pf ps f g) :
    (edges c).filter ((X).Inc (dartTail X g)) = {f.1, g.1} := by
  ext e
  rw [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨he, hi⟩
    obtain ⟨d, hd, rfl⟩ := mem_edges.mp he
    rcases (incident_iff H pf ps d _).mp hi with ht | hh
    · have hdg := List.inj_on_of_nodup_map (hc.map_tail_perm.nodup_iff.mpr hc.nodup) hd hg ht
      exact Or.inr (congrArg Prod.fst hdg)
    · have hdf := List.inj_on_of_nodup_map hc.nodup hd hf (hh.trans h.1)
      exact Or.inl (congrArg Prod.fst hdf)
  · rintro (rfl | rfl)
    · exact ⟨edge_mem hf, (incident_iff H pf ps f _).mpr (Or.inr h.1.symm)⟩
    · exact ⟨edge_mem hg, (X).inc_tail g⟩

theorem edge_even (hl : (X).IsLoopless) (hc : IsOCyc H pf ps U x c) :
    (X).IsEven (edges c) := by
  intro v
  by_cases hv : v ∈ (X).support (edges c)
  · rw [support_eq H pf ps hc, List.mem_toFinset, ← hc.map_tail_perm.mem_iff] at hv
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hv
    obtain ⟨f, hf, h⟩ := pred_mem H pf ps hc hg
    rw [← (X).card_filter_inc_eq_degIn hl, incident_pair H pf ps hc hf hg h,
      card_pair (link_ne H pf ps hl h)]
    exact ⟨1, rfl⟩
  · have hz : (X).degIn (edges c) v = 0 := by
      by_contra h
      exact hv (mem_support_iff_degIn_ne_zero.mpr h)
    rw [hz]
    exact ⟨0, rfl⟩

theorem edge_connected (hc : IsOCyc H pf ps U x c) :
    (X).IsConnAt (edges c) x := by
  have hch : c.IsChain (fun a b => a ∈ c ∧ Link H pf ps a b) :=
    hc.chain'.imp_of_mem_imp fun _ _ ha _ hab => ⟨ha, hab⟩
  have hreach : ∀ d ∈ c, (X).Reach (edges c) x (dartTail X d) := by
    refine hch.induction (fun d => (X).Reach (edges c) x (dartTail X d)) c ?_ ?_
    · intro a b hab ha
      rw [hab.2.1]
      have hf := reach_fst_of_incident (H := X) (edge_mem hab.1) ((X).inc_tail a) ha
      rcases (X).inc_head a with h | h
      · exact h ▸ hf
      · exact h ▸ reach_snd_of_reach_fst (edge_mem hab.1) hf
    · intro hne
      rw [hc.tail_head]
  constructor
  · rw [support_eq H pf ps hc, List.mem_toFinset]
    exact List.mem_map.mpr ⟨_, List.getLast_mem hc.ne_nil, hc.head_getLast⟩
  · intro e he
    obtain ⟨d, hd, rfl⟩ := mem_edges.mp he
    exact reach_fst_of_incident (edge_mem hd) ((X).inc_tail d) (hreach d hd)

/-- Each residual port cycle is a genuine connected even edge set through its launch. -/
theorem mem_polymer (hl : (X).IsLoopless) (hc : IsOCyc H pf ps U x c) :
    edges c ∈ (X).polymersThrough x U := by
  refine mem_polymersThrough.mpr ⟨subset_inside_iff.mpr ?_,
    edge_even H pf ps hl hc, edge_connected H pf ps hc⟩
  intro v hv
  rw [support_eq H pf ps hc, List.mem_toFinset] at hv
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
  exact (hc.present d hd).2

end CriticalCounting.Ising.PortEvents.Polymer

