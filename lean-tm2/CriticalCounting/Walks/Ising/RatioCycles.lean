import CriticalCounting.Walks.Ising.RatioNet
import CriticalCounting.Walks.Ising.RatioPaths
import CriticalCounting.Ising.PortEvents.ToWord

/-!
# Walks/Ising/RatioCycles: closing first-hit paths into cycles (port network)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2, proof of
Lemma 2.1 (`paper/critical-counting-walks.tex`, lines ~124–133):

> In the spin expansion precisely the even subgraphs survive. Here these are disjoint simple
> cycles. Write `Z_D` for their total weight in an induced subgraph `D`, including the empty
> family. ... At most two edges at `v` remain since the original predecessor belongs to `S`. If
> either required edge is absent in `D`, both expressions equal one. ... Ending on `c` selects
> each simple cycle `C` through `v` once, in the direction starting on `b`. ... The turn
> probabilities, including `Q_cb`, telescope by (2.1), giving weight `∏_{a∈C} t_a` after the `r`
> factors. Summing according to the cycle at `v` proves the claim.

Here `X = H.expand Δ pf ps` is the port expansion, `N = portNet H pf ps` its turn network, and
`Z_D = X.ZEven D` the even-subgraph sum of the induced subgraph `X[D]`
(`Ising/CycleRecursion.lean`; `Z_induce` identifies it with the normalized Ising partition
function of `X[D]`).

## Main results

* `isOCyc_of_mem_paths`, `mem_paths_of_isOCyc`: a dart path `π` from `b` (leaving `v`) to `c`
  with heads in `D − v` except the last, closed by the allowed turn `c → b`, is exactly an
  oriented simple cycle word of `X[D]` rooted at `v` (`WalkNorm.IsOCyc`) starting with `b`.
* `Q_mul_pathWt`: `Q_cb · wt(π) = ∏_{f ∈ π} t_f` (the `h`'s telescope around the closed walk and
  `r = t/w`).
* `cycle_identity`: if every two darts leaving `v` inside `D` with distinct edges include `b`
  (at most two edges at `v` remain, one of them that of `b`), then
  `Z_{D−v} + ∑_c Q_cb · num(D−v) b c = Z_D`.  The polymers (connected even edge sets) through `v`
  are matched with the cycle words starting with `b` using `PortEvents.Polymer.root_word` and
  `same_start`, and the deletion identity `ZEven_eq_add_sum` finishes.
* `two_edges_of_arrival`, `two_edges_of_degree_le_two`: the hypothesis of `cycle_identity` holds
  at `v = head a` when `tail a ∉ D` and `Q_ab ≠ 0` (degree at most three), and at a vertex of
  degree at most two.

## Deviations

* The paper's case distinction "if either required edge is absent in `D`, both expressions equal
  one" is not separate here: the cycle identity covers it (both sums are then empty).
* `heads π` is the set of all heads of `π`; for a cycle word it is the vertex set `V(C)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph
open CriticalCounting.Ising.WalkNorm CriticalCounting.Ising.PortEvents
open CriticalCounting.Ising.PortEvents.Polymer

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)

local notation "X" => H.expand Δ pf ps

/-- `Link` (nonreversing continuation) is `Q ≠ 0` in the port network. -/
lemma link_iff_Q_ne_zero (hΔ : 2 ≤ Δ) (a b : XDart V E Δ) :
    Link H pf ps a b ↔ (portNet H pf ps).Q a b ≠ 0 := by
  rw [portNet_Q_ne_zero_iff H pf ps hΔ]
  rfl

/-- The dart factor of the port network is `PortEvents.signedRatio`. -/
lemma portNet_r_eq_signedRatio : (portNet H pf ps).r = signedRatio H pf ps := rfl

/-- Each dart of a chain starting with `b` is `b` or follows a dart of the chain. -/
lemma mem_chain_pred {α : Type*} {R : α → α → Prop} :
    ∀ (b : α) (m : List α), (b :: m).IsChain R → ∀ f ∈ b :: m, f = b ∨ ∃ g ∈ b :: m, R g f
  | b, [], _, f, hf => Or.inl (List.mem_singleton.1 hf)
  | b, b' :: m, hc, f, hf => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hf with rfl | hf
    · exact Or.inl rfl
    · rcases mem_chain_pred b' m hc.2 f hf with rfl | ⟨g, hg, hgf⟩
      · exact Or.inr ⟨b, List.mem_cons_self, hc.1⟩
      · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hgf⟩

lemma eq_cons_of_head? {α : Type*} {π : List α} {b : α} (h : π.head? = some b) :
    ∃ m, π = b :: m := by
  cases π with
  | nil => simp at h
  | cons x m => simp only [List.head?_cons, Option.some.injEq] at h; exact ⟨m, by rw [h]⟩

/-- **Paths closing into cycles are cycle words.** -/
theorem isOCyc_of_mem_paths (hΔ : 2 ≤ Δ) {U : Finset (V × Fin Δ)} {v : V × Fin Δ} (hv : v ∈ U)
    {b c : XDart V E Δ} (hb : dartTail X b = v) {π : List (XDart V E Δ)}
    (hπ : π ∈ (portNet H pf ps).paths (U.erase v) b c) (hq : (portNet H pf ps).Q c b ≠ 0) :
    IsOCyc H pf ps U v π := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ((portNet H pf ps).mem_paths (U.erase v) b c π).1 hπ
  obtain ⟨m, rfl⟩ := eq_cons_of_head? h1
  have hcb := (link_iff_Q_ne_zero H pf ps hΔ c b).2 hq
  have hcv : dartHead X c = v := hcb.1.symm.trans hb
  have hlast : (b :: m).getLast (List.cons_ne_nil b m) = c := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b m), Option.some.injEq] at h2
    exact h2
  have hhead : ∀ f ∈ b :: m, dartHead X f ∈ U := by
    intro f hf
    by_cases hfc : f = c
    · rw [hfc, hcv]; exact hv
    · exact mem_of_mem_erase (h5 f hf hfc)
  have hchain : (b :: m).IsChain (Link H pf ps) :=
    h3.imp fun x y hxy => (link_iff_Q_ne_zero H pf ps hΔ x y).2 hxy
  refine ⟨List.cons_ne_nil b m, ?_, ?_, ?_, h4⟩
  · intro f hf
    refine ⟨?_, hhead f hf⟩
    rcases mem_chain_pred b m hchain f hf with rfl | ⟨g, hg, hgf⟩
    · rw [hb]; exact hv
    · rw [hgf.1]; exact hhead g hg
  · apply (Cycle.chain_ne_nil _ (List.cons_ne_nil b m)).mpr
    rw [hlast]
    cases m with
    | nil => exact List.isChain_cons_cons.2 ⟨hcb, List.isChain_singleton _⟩
    | cons b' m' => exact List.isChain_cons_cons.2 ⟨hcb, hchain⟩
  · intro l hl
    rw [h2, Option.mem_def, Option.some.injEq] at hl
    rw [← hl, hcv]

/-- **Cycle words starting with `b` are closed paths.** -/
theorem mem_paths_of_isOCyc (hΔ : 2 ≤ Δ) {U : Finset (V × Fin Δ)} {v : V × Fin Δ}
    {b : XDart V E Δ} {π : List (XDart V E Δ)} (hc : IsOCyc H pf ps U v π) (hb : π.head? = some b) :
    π ∈ (portNet H pf ps).paths (U.erase v) b (π.getLast hc.ne_nil) ∧
      (portNet H pf ps).Q (π.getLast hc.ne_nil) b ≠ 0 := by
  obtain ⟨m, rfl⟩ := eq_cons_of_head? hb
  have hlv := hc.head_getLast
  refine ⟨((portNet H pf ps).mem_paths _ _ _ _).2 ⟨hb, List.getLast?_eq_some_getLast _,
    hc.chain'.imp fun x y hxy => (link_iff_Q_ne_zero H pf ps hΔ x y).1 hxy, hc.nodup, ?_, ?_⟩, ?_⟩
  · intro f hf hfc
    refine mem_erase.2 ⟨fun hfv => hfc ?_, (hc.present f hf).2⟩
    exact List.inj_on_of_nodup_map hc.nodup hf (List.getLast_mem _) (hfv.trans hlv.symm)
  · intro h
    have h' : dartHead X ((b :: m).getLast hc.ne_nil) ∈ U.erase v := h
    rw [hlv] at h'
    exact notMem_erase v U h'
  · exact (link_iff_Q_ne_zero H pf ps hΔ _ _).1 hc.link_last_first

/-- The product of turn weights along `b :: m` is the word probability of `m` from `b`. -/
lemma qprod_eq_wordProb : ∀ (b : XDart V E Δ) (m : List (XDart V E Δ)),
    (portNet H pf ps).qprod (b :: m) = wordProb H pf ps univ b m
  | b, [] => rfl
  | b, b' :: m => by
    rw [TurnNet.qprod, qprod_eq_wordProb b' m, wordProb]
    rfl

/-- **The weight of a closed path.** `Q_cb · wt(π) = ∏_{f ∈ π} t_f`. -/
theorem Q_mul_pathWt (hΔ : 2 ≤ Δ) {U : Finset (V × Fin Δ)} {v : V × Fin Δ}
    {b : XDart V E Δ} {π : List (XDart V E Δ)} (hc : IsOCyc H pf ps U v π) (hb : π.head? = some b) :
    (portNet H pf ps).Q (π.getLast hc.ne_nil) b * (portNet H pf ps).pathWt π =
      (π.map fun f => (X).t f.1).prod := by
  obtain ⟨m, rfl⟩ := eq_cons_of_head? hb
  have hw : IsWord H pf ps univ b m :=
    isWord_of_chain H pf ps b m hc.chain' fun f _ => by simp [Present]
  have hlink := hc.link_last_first
  set c := (b :: m).getLast hc.ne_nil with hcdef
  have hQ : (portNet H pf ps).Q c b = w b * h b / h c := by
    rw [portNet_Q_eq, if_pos ⟨hlink.1, hlink.2⟩]
  rw [TurnNet.pathWt, qprod_eq_wordProb, wordProb_eq H pf ps hΔ univ b m hw, hQ,
    ← signedRatio_restore H pf ps hΔ (b :: m), ← portNet_r_eq_signedRatio]
  have hbpos := (h_pos hΔ b).ne'
  have hcpos := (h_pos hΔ c).ne'
  have hww : wordWeight (b :: m) = w b * wordWeight m := by
    rw [wordWeight, wordWeight, List.map_cons, List.prod_cons]
  rw [hww, ← hcdef]
  field_simp

/-- The heads of a cycle word form the vertex set of its edge set. -/
lemma heads_eq_support {U : Finset (V × Fin Δ)} {v : V × Fin Δ} {π : List (XDart V E Δ)}
    (hc : IsOCyc H pf ps U v π) : (portNet H pf ps).heads π = (X).support (edges π) :=
  (support_eq H pf ps hc).symm

/-- Darts leaving the same vertex along the same edge are equal (the expansion is loopless). -/
lemma fst_ne_of_tail_eq (hinj : Function.Injective (H.endPort pf ps)) {f g : XDart V E Δ}
    (ht : dartTail X f = dartTail X g) (hne : f ≠ g) : f.1 ≠ g.1 := fun h =>
  hne ((X).eq_of_fst_eq_of_tail_eq (expand_loopless H pf ps hinj) h ht)

/-- A set of darts leaving `v` has at most `degree v` elements. -/
lemma card_le_degree (hinj : Function.Injective (H.endPort pf ps)) (v : V × Fin Δ)
    (T : Finset (XDart V E Δ)) (hT : ∀ f ∈ T, dartTail X f = v) : T.card ≤ (X).degree v := by
  have hl := expand_loopless H pf ps hinj
  have hinjT : Set.InjOn Prod.fst (T : Set (XDart V E Δ)) := by
    intro f hf g hg hfg
    by_contra hne
    exact fst_ne_of_tail_eq H pf ps hinj ((hT f hf).trans (hT g hg).symm) hne hfg
  rw [← card_image_of_injOn hinjT]
  have hdeg : (X).degree v = #(univ.filter ((X).Inc v)) := by
    rw [card_filter_inc_eq_degIn (H.expand Δ pf ps) hl univ v]
    rfl
  rw [hdeg]
  refine card_le_card fun e he => ?_
  obtain ⟨f, hf, rfl⟩ := mem_image.1 he
  rw [mem_filter]
  exact ⟨mem_univ _, hT f hf ▸ (X).inc_tail f⟩

/-- **At the head of an arrival from outside `D`, two darts leaving inside `D` with distinct
edges include `b`.** (Degree at most three; the edge of `a` and the edge of `b` are two of
them.) -/
theorem two_edges_of_arrival (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    {U : Finset (V × Fin Δ)} {a b : XDart V E Δ} (hta : dartTail X a ∉ U)
    (hq : (portNet H pf ps).Q a b ≠ 0) :
    ∀ f g : XDart V E Δ, dartTail X f = dartHead X a → dartTail X g = dartHead X a →
      dartHead X f ∈ U → dartHead X g ∈ U → f.1 ≠ g.1 → f = b ∨ g = b := by
  intro f g hf hg hfU hgU hfg
  by_contra hcon
  push Not at hcon
  obtain ⟨hfb, hgb⟩ := hcon
  obtain ⟨hab1, hab2⟩ := (portNet_Q_ne_zero_iff H pf ps hΔ a b).1 hq
  have hra : dartTail X (rev a) = dartHead X a := dartTail_rev' H pf ps a
  have hraf : rev a ≠ f := fun h => hta (by rw [← dartHead_rev' H pf ps a, h]; exact hfU)
  have hrag : rev a ≠ g := fun h => hta (by rw [← dartHead_rev' H pf ps a, h]; exact hgU)
  have hrab : rev a ≠ b := fun h => hab2 h.symm
  have hfg' : f ≠ g := fun h => hfg (h ▸ rfl)
  have hcard := card_le_degree H pf ps hinj (dartHead X a) {rev a, b, f, g} (by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hra
    · exact hab1
    · exact hf
    · exact hg)
  have h4 : ({rev a, b, f, g} : Finset (XDart V E Δ)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hfg']
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hfb, Ne.symm hgb⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hrab, hraf, hrag⟩
  have h3 := degree_expand_le H pf ps hinj (dartHead X a)
  omega

/-- **At a vertex of degree at most two, two darts leaving it with distinct edges include any
given dart `b` leaving it.** -/
theorem two_edges_of_degree_le_two (hinj : Function.Injective (H.endPort pf ps))
    {x : V × Fin Δ} (hx : (X).degree x ≤ 2) {b : XDart V E Δ} (hb : dartTail X b = x) :
    ∀ f g : XDart V E Δ, dartTail X f = x → dartTail X g = x → f.1 ≠ g.1 → f = b ∨ g = b := by
  intro f g hf hg hfg
  by_contra hcon
  push Not at hcon
  obtain ⟨hfb, hgb⟩ := hcon
  have hfg' : f ≠ g := fun h => hfg (h ▸ rfl)
  have hcard := card_le_degree H pf ps hinj x {b, f, g} (by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hb
    · exact hf
    · exact hg)
  have h3 : ({b, f, g} : Finset (XDart V E Δ)).card = 3 := by
    rw [card_insert_of_notMem, card_pair hfg']
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨Ne.symm hfb, Ne.symm hgb⟩
  omega

/-- **The cycle identity.** Let `v ∈ D` and `b` leave `v`, and suppose any two darts leaving `v`
inside `D` with distinct edges include `b`.  Then
`Z_{D−v} + ∑_c Q_cb · num(D−v) b c = Z_D`, where `num` is the path numerator with `Z = X.ZEven`.
-/
theorem cycle_identity (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    {U : Finset (V × Fin Δ)} {v : V × Fin Δ} (hv : v ∈ U) {b : XDart V E Δ}
    (hb : dartTail X b = v)
    (hHv : ∀ f g : XDart V E Δ, dartTail X f = v → dartTail X g = v →
      dartHead X f ∈ U → dartHead X g ∈ U → f.1 ≠ g.1 → f = b ∨ g = b) :
    (X).ZEven (U.erase v) +
        ∑ c, (portNet H pf ps).Q c b * (portNet H pf ps).num (X).ZEven (U.erase v) b c =
      (X).ZEven U := by
  have hl := expand_loopless H pf ps hinj
  have hdeg := H.degree_expand_le pf ps hinj
  set N := portNet H pf ps with hN
  rw [(X).ZEven_eq_add_sum v U]
  congr 1
  -- expand the numerators over paths and collect into one sum over (last dart, path)
  have e1 : ∑ c, N.Q c b * N.num (X).ZEven (U.erase v) b c =
      ∑ x ∈ (univ.sigma fun c => N.paths (U.erase v) b c).filter (fun x => N.Q x.1 b ≠ 0),
        N.Q x.1 b * (N.pathWt x.2 * (X).ZEven (U.erase v \ N.heads x.2)) := by
    rw [sum_filter_of_ne (fun x _ hx => left_ne_zero_of_mul hx), sum_sigma]
    refine sum_congr rfl fun c _ => ?_
    rw [TurnNet.num_eq_sum_paths, mul_sum]
  rw [e1]
  refine sum_bij (fun x _ => edges x.2) ?_ ?_ ?_ ?_
  · -- maps into the polymers through `v`
    intro x hx
    rw [mem_filter, mem_sigma] at hx
    exact mem_polymer H pf ps hl (isOCyc_of_mem_paths H pf ps hΔ hv hb hx.1.2 hx.2)
  · -- injective
    rintro ⟨c, π⟩ hx ⟨c', π'⟩ hx' he
    rw [mem_filter, mem_sigma] at hx hx'
    have hc := isOCyc_of_mem_paths H pf ps hΔ hv hb hx.1.2 hx.2
    have hc' := isOCyc_of_mem_paths H pf ps hΔ hv hb hx'.1.2 hx'.2
    obtain ⟨h1, h2, -⟩ := (N.mem_paths _ _ _ _).1 hx.1.2
    obtain ⟨h1', h2', -⟩ := (N.mem_paths _ _ _ _).1 hx'.1.2
    have hπ : π = π' := by
      refine same_start H pf ps hl hc hc' he ?_
      rw [List.head_eq_iff_head?_eq_some, h1]
      exact (List.head_eq_iff_head?_eq_some _).1 rfl ▸ h1'.symm
    subst hπ
    have hcc : c = c' := Option.some.inj (h2.symm.trans h2')
    subst hcc
    rfl
  · -- surjective
    intro C hC
    obtain ⟨hw, hwe⟩ := root_word H pf ps hdeg hl hC
    set w := (X).rootT v C
    have hf1 : dartTail X (w.head hw.ne_nil) = v := hw.tail_head
    have hg1 : dartTail X (rev (w.getLast hw.ne_nil)) = v := by
      rw [dartTail_rev']; exact hw.head_getLast
    have hf2 : dartHead X (w.head hw.ne_nil) ∈ U := (hw.present _ (List.head_mem _)).2
    have hg2 : dartHead X (rev (w.getLast hw.ne_nil)) ∈ U := by
      rw [dartHead_rev']; exact (hw.present _ (List.getLast_mem _)).1
    have hfg : (w.head hw.ne_nil).1 ≠ (rev (w.getLast hw.ne_nil)).1 :=
      (link_ne H pf ps hl hw.link_last_first).symm
    rcases hHv _ _ hf1 hg1 hf2 hg2 hfg with hfb | hgb
    · have hhd : w.head? = some b := by rw [List.head?_eq_some_head hw.ne_nil, hfb]
      obtain ⟨hm, hq⟩ := mem_paths_of_isOCyc H pf ps hΔ hw hhd
      refine ⟨⟨w.getLast hw.ne_nil, w⟩, ?_, hwe⟩
      rw [mem_filter, mem_sigma]
      exact ⟨⟨mem_univ _, hm⟩, hq⟩
    · have hr := hw.reverse
      have hhd : ((w.map rev).reverse).head? = some b := by
        rw [List.head?_reverse, List.getLast?_map, List.getLast?_eq_some_getLast hw.ne_nil,
          Option.map_some, hgb]
      obtain ⟨hm, hq⟩ := mem_paths_of_isOCyc H pf ps hΔ hr hhd
      refine ⟨⟨((w.map rev).reverse).getLast hr.ne_nil, (w.map rev).reverse⟩, ?_, ?_⟩
      · rw [mem_filter, mem_sigma]
        exact ⟨⟨mem_univ _, hm⟩, hq⟩
      · change edges (revW w) = C
        rw [edges_reverse, hwe]
  · -- weights
    rintro ⟨c, π⟩ hx
    rw [mem_filter, mem_sigma] at hx
    have hc := isOCyc_of_mem_paths H pf ps hΔ hv hb hx.1.2 hx.2
    obtain ⟨h1, h2, -⟩ := (N.mem_paths _ _ _ _).1 hx.1.2
    have hlast : π.getLast hc.ne_nil = c := by
      rw [List.getLast?_eq_some_getLast hc.ne_nil, Option.some.injEq] at h2
      exact h2
    have hw := Q_mul_pathWt H pf ps hΔ hc h1
    rw [hlast] at hw
    simp only
    rw [← mul_assoc, hw, ← prod_edges H pf ps hc, ← heads_eq_support H pf ps hc]
    congr 2
    have hvπ : v ∈ N.heads π := by
      rw [← hc.head_getLast]
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.getLast_mem _, rfl⟩)
    ext y
    simp only [mem_sdiff, mem_erase]
    constructor
    · rintro ⟨⟨-, hy⟩, hyπ⟩
      exact ⟨hy, hyπ⟩
    · rintro ⟨hy, hyπ⟩
      exact ⟨⟨fun h => hyπ (h ▸ hvπ), hy⟩, hyπ⟩

end CriticalCounting.Walks.Ising
