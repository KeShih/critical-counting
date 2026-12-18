import CriticalCounting.Walks.Prop31.Join.JoinBound
import CriticalCounting.Walks.Prop31.Geom.Words
import CriticalCounting.Walks.Prop31.Geom.Induced

/-!
# Join/Masses: the exceptional masses of (eq:join) in the forms of lane L3 (Geom)

Paper (§8, "Joining two paths"): "On exceptional words use the individual bound and at most `n`
splits, and on exceptional prefixes use the crude bound." Blueprint B3 S8.29: "bad prefixes … raw
mass `≤ (n+1)Ce^{-10L⁴}` (I-51(b))"; "bad `ω` (I-51(b), I-52, all first edges allowed):
`≤ (n+1)Ce^{-L⁴}`".

`join_bound` takes the two exceptional masses as hypotheses (`hbadP`, `hbadW`). This file puts
them in the forms in which lane L3 proves its estimates, so that the assembler can feed L3's
theorems in directly:

* `resG_eq_green_onSet`: for `a ∈ W`, `resG G d W a b = green (onSet G W) d a b` (L3's path
  matrix of the current graph `G[W]`).
* `tree_nomW`, `tree_simpleAlive`: a word in the prefix tree of `s₀ = ⟨S₀, x, ι⟩` whose
  predecessor `q` (`P.nbr x ι = some q`) is not alive (`q ∉ S₀`) is simple-alive in L3's sense
  (`Geom.SimpleAlive P x ι q S₀`), and its nominal path is `vlist ++ [q]`.
* `sum_tree_filter`, `sum_tree_filter_le_SA`: the raw mass of the prefixes with a property of
  their vertex list, by length, and its bound by L3's simple-alive count (the form of
  `Geom.pathBound_words`).
* `sum_pathsIn_filter_le_rawMass`: `Σ_{ω ∈ SP(x,y), Q(ω reversed)} d^{-|ω|} ≤ ((d+1)/d) Σ_{t<|V|}
  rawMass G d [x] t (Q ∘ word [x])` — the loose start allows every first edge at the constant cost
  `(d+1)/d` (the form of `Geom.goodWord_raw`, `Geom.partition_raw`).

## Deviations

* None. (The predicates themselves — `b(N_all) ≤ S`, the partition of Lemma 5.2, the prior range —
  are chosen at assembly.)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Join

open Finset CriticalCounting CriticalCounting.Walks.HardCore
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### The residual Green entry is L3's path matrix of the current graph -/

lemma chain_onSet_of {W : Finset V} : ∀ l : List V, l.IsChain G.Adj → (∀ v ∈ l, v ∈ W) →
    l.IsChain (Geom.onSet G W).Adj
  | [], _, _ => List.IsChain.nil
  | [a], _, _ => List.isChain_singleton a
  | a :: b :: l, h, hW => by
    obtain ⟨hab, h'⟩ := List.isChain_cons_cons.mp h
    exact List.isChain_cons_cons.mpr ⟨⟨hab, hW a (by simp), hW b (by simp)⟩,
      chain_onSet_of (b :: l) h' fun v hv => hW v (List.mem_cons_of_mem a hv)⟩

/-- For `a ∈ W`: `G_W(a, b)` (paths inside `W`) is the path matrix of `onSet G W` (L3). -/
theorem resG_eq_green_onSet {W : Finset V} {a : V} (ha : a ∈ W) (b : V) :
    resG G d W a b = green (Geom.onSet G W) d a b := by
  rw [resG, green_eq_sum_SP, ← sum_filter]
  congr 1
  ext l
  simp only [mem_pathsIn, mem_filter, mem_SP]
  constructor
  · rintro ⟨⟨hne, hnd, hch⟩, h1, h2, hW⟩
    exact ⟨⟨hne, hnd, chain_onSet_of l hch hW⟩, h1, h2⟩
  · rintro ⟨⟨hne, hnd, hch⟩, h1, h2⟩
    refine ⟨⟨hne, hnd, hch.imp fun _ _ h => h.1⟩, h1, h2, ?_⟩
    exact Geom.mem_of_chain_onSet ha l (List.singleton_suffix_iff_getLast?_eq_some.mpr h1) hch

/-! ### Tree words are simple-alive (L3's `SimpleAlive`) -/

variable {P : PortNumbering G d}

lemma child_inc {s s' : HState V d} {k : Fin d} (h : P.child s k = some s') :
    s'.inc = P.backPort s'.x s.x := by
  unfold PortNumbering.child at h
  rcases hu : P.slotNbr s k with _ | u
  · rw [hu] at h; simp at h
  · rw [hu] at h
    simp only [Option.bind_some] at h
    by_cases hmem : u ∈ P.childSet s k
    · rw [if_pos hmem] at h; cases h; rfl
    · rw [if_neg hmem] at h; cases h

/-- The nominal chain of a tree word (L3's `nomW`) is its dart and `vlist ++ [q]`. -/
theorem tree_nomW {S₀ : Finset V} {x q : V} {ι : Fin (d + 1)} :
    ∀ {t : ℕ} {w : Word d t}, Live P ⟨S₀, x, ι⟩ t w →
      Geom.nomW P x ι q t w = some (((stOf P ⟨S₀, x, ι⟩ t w).x, (stOf P ⟨S₀, x, ι⟩ t w).inc),
        vlist P ⟨S₀, x, ι⟩ t w ++ [q])
  | 0, _, _ => rfl
  | t + 1, w, h => by
    have ih := tree_nomW (q := q) (live_init h)
    have hc := child_stOf h
    obtain ⟨hs, -, -⟩ := child_eq_some hc
    have hinc := child_inc hc
    simp only [Geom.nomW, ih, Option.bind_some]
    unfold PortNumbering.slotNbr at hs
    rw [hs]
    simp only [Option.map_some, vlist_succ, hinc, List.cons_append]

/-- Arrivals of a tree word are alive at the start. -/
lemma take_vlist_mem {s₀ : HState V d} : ∀ {t : ℕ} {w : Word d t}, Live P s₀ t w →
    ∀ v ∈ (vlist P s₀ t w).take t, v ∈ s₀.S
  | 0, _, _ => by simp
  | t + 1, w, h => by
    intro v hv
    rw [vlist_succ, List.take_succ_cons] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact stOf_sub h (stOf_succ_mem h)
    · exact take_vlist_mem (live_init h) v hv

/-- **Tree words are simple-alive** (L3's `SimpleAlive`) when the predecessor is not alive. -/
theorem tree_simpleAlive {S₀ : Finset V} {x q : V} {ι : Fin (d + 1)} (hq : P.nbr x ι = some q)
    (hqS : q ∉ S₀) {t : ℕ} {w : Word d t} (h : Live P ⟨S₀, x, ι⟩ t w) :
    Geom.SimpleAlive P x ι q S₀ t w ∧
      Geom.nomPath P x ι q t w = vlist P ⟨S₀, x, ι⟩ t w ++ [q] := by
  have hn := tree_nomW (q := q) h
  have hp : Geom.nomPath P x ι q t w = vlist P ⟨S₀, x, ι⟩ t w ++ [q] := by
    unfold Geom.nomPath; rw [hn]; rfl
  refine ⟨⟨by rw [hn]; rfl, ?_, ?_⟩, hp⟩
  · rw [hp, List.nodup_append]
    refine ⟨vlist_nodup h, List.nodup_singleton q, fun a ha b hb hab => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb; subst hab
    -- `q` is neither `x` (adjacent) nor an arrival (alive)
    have hxq : x ≠ a := ((P.adj_iff x a).mpr ⟨ι, hq⟩).ne
    have hlen := length_vlist (P := P) (s₀ := ⟨S₀, x, ι⟩) t w
    have hsplit := List.take_append_drop t (vlist P ⟨S₀, x, ι⟩ t w)
    have hdrop : (vlist P ⟨S₀, x, ι⟩ t w).drop t = [x] := by
      have h1 : ((vlist P ⟨S₀, x, ι⟩ t w).drop t).length = 1 := by
        rw [List.length_drop, hlen]; omega
      have h2 := vlist_getLast (P := P) (s₀ := ⟨S₀, x, ι⟩) t w
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp h1
      rw [hc]
      rw [← hsplit, hc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h2
      simpa using h2
    rw [← hsplit, hdrop, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | ha
    · exact hqS (take_vlist_mem h a ha)
    · exact hxq ha.symm
  · intro v hv
    rw [hp, List.take_append_of_le_length (by rw [length_vlist]; omega)] at hv
    exact take_vlist_mem h v hv

/-! ### Raw mass of exceptional prefixes -/

variable {s₀ : HState V d}

/-- The mass of prefixes with a property of their vertex list, length by length. -/
theorem sum_tree_filter (Q : List V → Prop) [DecidablePred Q] :
    ∑ p ∈ (tree P s₀).filter (fun p => Q (vlist P s₀ p.1 p.2)), ((d : ℝ) ^ p.1)⁻¹
      = ∑ t ∈ range (Fintype.card V), ((d : ℝ) ^ t)⁻¹ *
          ((univ.filter fun w : Word d t => Live P s₀ t w ∧ Q (vlist P s₀ t w)).card : ℝ) := by
  rw [tree, filter_sigma, sum_sigma]
  refine sum_congr rfl fun t _ => ?_
  simp only [filter_filter, sum_const, nsmul_eq_mul]
  ring

open scoped Classical in
/-- **Bad prefixes in L3's form**: for the start `⟨S₀, x, ι⟩` with dead predecessor `q`, the
prefix mass of `Q(vlist)` is at most the sum over lengths of L3's simple-alive word mass of
`Q(nomPath.dropLast)` (the form of `Geom.pathBound_words`). -/
theorem sum_tree_filter_le_SA {S₀ : Finset V} {x q : V} {ι : Fin (d + 1)}
    (hq : P.nbr x ι = some q) (hqS : q ∉ S₀) (Q : List V → Prop) [DecidablePred Q] :
    ∑ p ∈ (tree P ⟨S₀, x, ι⟩).filter (fun p => Q (vlist P ⟨S₀, x, ι⟩ p.1 p.2)), ((d : ℝ) ^ p.1)⁻¹
      ≤ ∑ t ∈ range (Fintype.card V), ((d : ℝ) ^ t)⁻¹ *
          ((univ.filter fun w : Word d t => Geom.SimpleAlive P x ι q S₀ t w ∧
            Q (Geom.nomPath P x ι q t w).dropLast).card : ℝ) := by
  rw [sum_tree_filter]
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Nat.cast_le.mpr (card_le_card fun w hw => ?_)
  obtain ⟨-, hl, hQ⟩ := mem_filter.mp hw
  obtain ⟨hSA, hp⟩ := tree_simpleAlive hq hqS hl
  refine mem_filter.mpr ⟨mem_univ _, hSA, ?_⟩
  rw [hp, List.dropLast_concat]
  exact hQ

/-! ### Raw mass of exceptional joined words (loose start, all first edges) -/

lemma runW_loose {x : V} {l : List V} {t : ℕ} (hd : 1 ≤ d) (hl : l.length = t + 1) :
    ((d : ℝ) ^ t)⁻¹ ≤ ((d : ℝ) + 1) / d * runW d [x] l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold runW
  simp only [List.length_singleton, hl, Nat.add_sub_cancel]
  rcases t with _ | s
  · simp only [pow_zero, inv_one, range_zero, prod_empty, mul_one]
    rw [le_div_iff₀ hd0]; linarith
  · rw [prod_range_succ]
    have hlast : slots d (l.drop (s + 1)) = (d : ℝ) + 1 := by
      unfold slots; rw [if_pos (by rw [List.length_drop, hl]; omega)]
    have hrest : ∏ i ∈ range s, (slots d (l.drop (i + 1)))⁻¹ = ((d : ℝ) ^ s)⁻¹ := by
      have hc : ∀ i ∈ range s, (slots d (l.drop (i + 1)))⁻¹ = (d : ℝ)⁻¹ := by
        intro i hi
        have : ¬ (l.drop (i + 1)).length ≤ 1 := by
          rw [List.length_drop, hl]; have := mem_range.mp hi; omega
        unfold slots; rw [if_neg this]
      rw [prod_congr rfl hc, prod_const, card_range, inv_pow]
    rw [hlast, hrest, pow_succ]
    field_simp
    exact le_rfl

/-- **Bad joined words in L3's form**: `Σ_{ω ∈ SP(x,y), Q(ω reversed)} d^{-|ω|}` is at most
`(d+1)/d` times the raw mass, summed over lengths, of `Q ∘ word [x]` for the bare run from the
loose start `[x]` (the form of `Geom.goodWord_raw`, `Geom.partition_raw`). -/
theorem sum_pathsIn_filter_le_rawMass (hd : 1 ≤ d) (x y : V) (Q : List V → Prop)
    [DecidablePred Q] :
    ∑ ω ∈ (pathsIn G univ x y).filter (fun ω => Q ω.reverse), wt d ω
      ≤ ((d : ℝ) + 1) / d * ∑ t ∈ range (Fintype.card V),
          Geom.rawMass G d [x] t (fun l => Q (word [x] l)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  unfold Geom.rawMass
  simp_rw [mul_sum]
  rw [sum_sigma']
  refine sum_le_sum_of_injOn' (fun ω => (⟨ω.length - 1, ω⟩ : Σ _ : ℕ, List V)) ?_ ?_ ?_ ?_
  · intro a _ b _ h
    simp only [Sigma.mk.injEq] at h
    exact eq_of_heq h.2
  · intro ω hω
    obtain ⟨hp, hQ⟩ := mem_filter.mp hω
    obtain ⟨hSP, h1, -, -⟩ := mem_pathsIn.mp hp
    refine mem_sigma.mpr ⟨mem_range.mpr (length_lt_of_mem_SP hSP), ?_⟩
    have hpos := List.length_pos_of_ne_nil (mem_SP.mp hSP).1
    dsimp only
    exact mem_spaths_iff_SP.mpr ⟨hSP, by omega, h1⟩
  · intro ω hω
    obtain ⟨hp, hQ⟩ := mem_filter.mp hω
    obtain ⟨hSP, -, -, -⟩ := mem_pathsIn.mp hp
    have hpos := List.length_pos_of_ne_nil (mem_SP.mp hSP).1
    have hw : word [x] ω = ω.reverse := by
      unfold word; rw [List.length_singleton, List.take_of_length_le (by omega)]
    simp only
    rw [hw, if_pos hQ]
    unfold wt
    exact runW_loose hd (by omega)
  · intro b _
    refine mul_nonneg hc ?_
    split_ifs
    · unfold runW; exact prod_nonneg fun i _ => inv_nonneg.mpr (slots_pos hd _).le
    · exact le_rfl

end CriticalCounting.Walks.Prop31.Join
