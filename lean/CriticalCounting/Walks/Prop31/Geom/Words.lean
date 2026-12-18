import CriticalCounting.Walks.Prop31.Geom.PathBound
import CriticalCounting.HardCore.History

/-!
# From slot words to the raw walk; the path bound in the form used by §4 (interface I-51)

Paper (§3, "Histories"): "The nominal chain chooses a uniform nonreverse slot, ignoring earlier
deletions. A missing slot goes to a dummy." (§4) "We also use the fact, proved in Lemma 5.1, that
a nominal path stopped before a repeat or death has `b(A) ≤ P₀` except on mass `e^{-L⁴}`."

Interface I-51 of the working proof plan for §4:
`d^{-t} #{w ∈ Word d t : SA(σ,w) ∧ b_{S_*}(1_{N[q]} + Σ_{i ≤ t} 1_{N[x_i]}) > C₀ L^{K₀}} ≤ e^{-L⁴}`,
where *simple-alive* `SA(σ,w)`: every nominal dart of `w` from `σ = (x, ι)` is present, the
arrivals `x_1, …, x_t` lie in `S_*`, and `q, x_0, …, x_t` are pairwise distinct (`pred σ = q`);
`b_{S_*}(A) = max_{y ∈ S_*} Σ_z 𝒢_{S_*}(y,z) A(z)` with the path matrix of `G[S_*]`.

## Objects

* `nomW P x ι q t w`: the nominal dart chain of the slot word `w : Fin t → Fin d` from the dart
  `(x, ι)` (the blueprint's `nom`: slot `k` goes to `P.nbr y (κ.succAbove k)` with new incoming
  port `P.backPort v y`), together with the head-first list `[x_t, …, x_1, x, q]` of visited
  vertices; `none` once a slot is missing. `nomPath` is that list (`[]` if dead).
* `SimpleAlive P S x ι q t w`: all darts present, `q, x, x_1, …, x_t` pairwise distinct, the
  arrivals in `S`.
* The path matrix of `G[S]` is `green (onSet G S) d` (`Green.lean`); `nbW G l` is the multiplicity
  weight `Σ_{v ∈ l} 1_{N[v]}` of closed neighbourhoods in `G`.

## Results

* `words_le_rawMass`: for an injective port numbering, the uniform word mass of
  `{SA ∧ Q(path)}` is at most the raw mass at length `t` of `Q` for the bare run of
  `onSet G (insert q S)` from `[x, q]` (the walk in the current graph with the predecessor kept).
  Any event of `RunTree`/`Hazard`/`Partition` that is inherited by extensions transfers.
* `pathBound_words` (**I-51**): for `d ≥ 2`, injective ports, `x ∈ S`, `P.nbr x ι = some q`,
  `L ≥ 2 + log(n+2)`, `c₀ ≥ 0`, every `t`:
  `d^{-t} #{w : SA ∧ ∃ y ∈ S, Σ_z 𝒢_S(y,z) nbW(path w)(z) > pathConst d (c₀+2) L⁵ + cmax d} ≤
  e^{-c₀L⁴}`. With `c₀ = 1`: `C₀ = 3 pathConst d + cmax d`, `K₀ = 5` (`pathBound_words_I51`).

## Deviations

* Injective ports (`PortInj`, a hypothesis of `Prop31`) are assumed: without it a neighbour may sit
  on several ports and the uniform slot law is not the raw walk.
* `q ∉ S` is allowed: the walk is compared in `G[S ∪ {q}]`, whose path matrix dominates that of
  `G[S]` (`green_onSet_anti`); neighbourhoods are taken in `G` as in the blueprint.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Geom

open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### The nominal dart chain of a slot word -/

section Nominal

variable (P : CriticalCounting.PortNumbering G d) (x : V) (ι : Fin (d + 1)) (q : V)

/-- The nominal chain of the slot word `w` from the dart `(x, ι)`: current dart and the head-first
list of visited vertices, starting with `[x, q]`. -/
def nomW : (t : ℕ) → (Fin t → Fin d) → Option ((V × Fin (d + 1)) × List V)
  | 0, _ => some ((x, ι), [x, q])
  | t + 1, w => (nomW t (Fin.init w)).bind fun s =>
      (P.nbr s.1.1 (s.1.2.succAbove (w (Fin.last t)))).map
        fun v => ((v, P.backPort v s.1.1), v :: s.2)

/-- The head-first vertex list `[x_t, …, x_1, x, q]` of the slot word (`[]` if a slot is missing). -/
def nomPath (t : ℕ) (w : Fin t → Fin d) : List V := ((nomW P x ι q t w).map Prod.snd).getD []

/-- Simple-alive (`SA(σ, w)` of the blueprint) in the alive set `S`. -/
def SimpleAlive (S : Finset V) (t : ℕ) (w : Fin t → Fin d) : Prop :=
  (nomW P x ι q t w).isSome ∧ (nomPath P x ι q t w).Nodup ∧
    ∀ v ∈ (nomPath P x ι q t w).take t, v ∈ S

end Nominal

variable {P : CriticalCounting.PortNumbering G d} {x : V} {ι : Fin (d + 1)} {q : V}

lemma nomW_succ_eq_some {t : ℕ} {w : Fin (t + 1) → Fin d} {s : (V × Fin (d + 1)) × List V}
    (h : nomW P x ι q (t + 1) w = some s) :
    ∃ s₀ v, nomW P x ι q t (Fin.init w) = some s₀ ∧
      P.nbr s₀.1.1 (s₀.1.2.succAbove (w (Fin.last t))) = some v ∧
      s = ((v, P.backPort v s₀.1.1), v :: s₀.2) := by
  simp only [nomW, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨s₀, h0, v, hv, rfl⟩ := h
  exact ⟨s₀, v, h0, hv, rfl⟩

/-- Shape of the nominal chain: the list has length `t + 2`, ends with `[x, q]`, is an adjacency
chain of `G`, and its head is the current vertex. -/
lemma nomW_spec (hq : P.nbr x ι = some q) :
    ∀ (t : ℕ) (w : Fin t → Fin d) (s : (V × Fin (d + 1)) × List V),
      nomW P x ι q t w = some s →
      s.2.length = t + 2 ∧ [x, q] <:+ s.2 ∧ s.2.IsChain G.Adj ∧ s.2.head? = some s.1.1 := by
  intro t
  induction t with
  | zero =>
    intro w s h
    simp only [nomW, Option.some.injEq] at h
    subst h
    refine ⟨rfl, List.suffix_refl _, ?_, rfl⟩
    exact List.isChain_cons_cons.2 ⟨(P.adj_iff x q).2 ⟨ι, hq⟩, List.isChain_singleton q⟩
  | succ t ih =>
    intro w s h
    obtain ⟨s₀, v, h0, hv, rfl⟩ := nomW_succ_eq_some h
    obtain ⟨hlen, hsuf, hc, hhead⟩ := ih _ s₀ h0
    refine ⟨by simp [hlen], hsuf.trans (List.suffix_cons _ _), ?_, rfl⟩
    obtain ⟨a, l', hl'⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
      (by omega : 0 < s₀.2.length))
    rw [hl'] at hc hhead ⊢
    simp only [List.head?_cons, Option.some.injEq] at hhead
    refine List.isChain_cons_cons.2 ⟨?_, hc⟩
    rw [hhead]
    exact ((P.adj_iff s₀.1.1 v).2 ⟨_, hv⟩).symm

/-- With injective ports the slot word is recovered from its vertex list. -/
lemma nomW_inj (hinj : ∀ v i j u, P.nbr v i = some u → P.nbr v j = some u → i = j) :
    ∀ (t : ℕ) (w w' : Fin t → Fin d) (s s' : (V × Fin (d + 1)) × List V),
      nomW P x ι q t w = some s → nomW P x ι q t w' = some s' → s.2 = s'.2 → w = w' ∧ s = s' := by
  intro t
  induction t with
  | zero =>
    intro w w' s s' h h' _
    simp only [nomW, Option.some.injEq] at h h'
    exact ⟨funext fun i => i.elim0, h.symm.trans h'⟩
  | succ t ih =>
    intro w w' s s' h h' he
    obtain ⟨s₀, v, h0, hv, rfl⟩ := nomW_succ_eq_some h
    obtain ⟨s₀', v', h0', hv', rfl⟩ := nomW_succ_eq_some h'
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, he'⟩ := he
    obtain ⟨hinit, rfl⟩ := ih _ _ _ _ h0 h0' he'
    have hport := hinj _ _ _ _ hv hv'
    have hlast : w (Fin.last t) = w' (Fin.last t) := Fin.succAbove_right_injective hport
    refine ⟨?_, rfl⟩
    rw [← Fin.snoc_init_self w, ← Fin.snoc_init_self w', hinit, hlast]

/-! ### Transfer to the raw walk in the current graph -/

/-- The raw weight from a directed start (`|q₀| ≥ 2`) is exactly `d^{-t}`. -/
lemma runW_eq_of_two_le {q₀ l : List V} (h2 : 2 ≤ q₀.length) {t : ℕ} (hl : l ∈ ext G t q₀) :
    runW d q₀ l = ((d : ℝ) ^ t)⁻¹ := by
  induction t generalizing l with
  | zero => rw [ext_zero, mem_singleton] at hl; subst hl; simp [runW_self]
  | succ t ih =>
    rw [ext_succ, mem_biUnion] at hl
    obtain ⟨p, hp, hstep⟩ := hl
    obtain ⟨v, p', w, rfl, -, -, rfl⟩ := mem_step.1 hstep
    have hlen := length_of_mem_ext hp
    rw [runW_cons (by omega), ih hp, slots, if_neg (by omega), pow_succ, mul_inv]

/-- Every vertex of the path of a simple-alive word lies in `S ∪ {q}`. -/
lemma nomPath_sub (hq : P.nbr x ι = some q) {S : Finset V} (hx : x ∈ S) {t : ℕ}
    {w : Fin t → Fin d} (hw : SimpleAlive P x ι q S t w) :
    ∀ v ∈ nomPath P x ι q t w, v ∈ insert q S := by
  obtain ⟨hsome, -, hS⟩ := hw
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hsome
  have hpath : nomPath P x ι q t w = s.2 := by simp [nomPath, hs]
  rw [hpath] at hS ⊢
  obtain ⟨hlen, hsuf, -, -⟩ := nomW_spec hq t w s hs
  intro v hv
  have hsplit : s.2 = s.2.take t ++ s.2.drop t := (List.take_append_drop t s.2).symm
  have hdrop : s.2.drop t = [x, q] := by
    obtain ⟨a, ha⟩ := hsuf
    have hal : a.length = t := by rw [← ha] at hlen; simp at hlen; omega
    rw [← ha, List.drop_left' hal]
  rw [hsplit, hdrop] at hv
  rcases List.mem_append.1 hv with h1 | h2
  · exact mem_insert_of_mem (hS v h1)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact mem_insert_of_mem hx
    · exact mem_insert_self _ _

/-- The path of a simple-alive word is a simple extension of `[x, q]` in `G[S ∪ {q}]`. -/
lemma nomPath_mem_ext (hq : P.nbr x ι = some q) {S : Finset V} (hx : x ∈ S) {t : ℕ}
    {w : Fin t → Fin d} (hw : SimpleAlive P x ι q S t w) :
    nomPath P x ι q t w ∈ ext (onSet G (insert q S)) t [x, q] := by
  have hmem := nomPath_sub hq hx hw
  obtain ⟨hsome, hnd, hS⟩ := hw
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hsome
  have hpath : nomPath P x ι q t w = s.2 := by simp [nomPath, hs]
  rw [hpath] at hnd hS hmem ⊢
  obtain ⟨hlen, hsuf, hc, -⟩ := nomW_spec hq t w s hs
  have hxq : x ≠ q := ((P.adj_iff x q).2 ⟨ι, hq⟩ : G.Adj x q).ne
  have hne : ([x, q] : List V) ≠ [] := List.cons_ne_nil _ _
  have hnd0 : ([x, q] : List V).Nodup := by simp [hxq]
  have hc0 : ([x, q] : List V).IsChain (onSet G (insert q S)).Adj :=
    List.isChain_cons_cons.2 ⟨⟨(P.adj_iff x q).2 ⟨ι, hq⟩, mem_insert_of_mem hx,
      mem_insert_self _ _⟩, List.isChain_singleton q⟩
  rw [mem_ext hne hnd0 hc0]
  refine ⟨by simpa using hlen, hsuf, hnd, ?_⟩
  exact hc.imp_of_mem_imp fun a b ha hb hab => ⟨hab, hmem a ha, hmem b hb⟩

/-- **Words versus raw walk.** For an injective port numbering, the uniform mass of the
simple-alive words whose path satisfies `Q` is at most the raw mass at length `t` of `Q` for the
bare run in `G[S ∪ {q}]` from `[x, q]`. -/
theorem words_le_rawMass (hd : 1 ≤ d)
    (hinj : ∀ v i j u, P.nbr v i = some u → P.nbr v j = some u → i = j)
    (hq : P.nbr x ι = some q) {S : Finset V} (hx : x ∈ S) (t : ℕ) (Q : List V → Prop)
    [DecidablePred Q] :
    ((d : ℝ) ^ t)⁻¹ * ((univ.filter fun w : Fin t → Fin d =>
        SimpleAlive P x ι q S t w ∧ Q (nomPath P x ι q t w)).card : ℝ) ≤
      rawMass (onSet G (insert q S)) d [x, q] t Q := by
  rw [card_eq_sum_ones, Nat.cast_sum, mul_sum, rawMass]
  refine sum_le_sum_of_injOn' (nomPath P x ι q t) ?_ ?_ ?_ ?_
  · intro w hw w' hw' he
    obtain ⟨-, ⟨hs, -, -⟩, -⟩ := mem_filter.1 (mem_coe.1 hw)
    obtain ⟨-, ⟨hs', -, -⟩, -⟩ := mem_filter.1 (mem_coe.1 hw')
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hs'
    have e1 : nomPath P x ι q t w = s.2 := by simp [nomPath, hs]
    have e2 : nomPath P x ι q t w' = s'.2 := by simp [nomPath, hs']
    exact (nomW_inj hinj t w w' s s' hs hs' (e1.symm.trans (he.trans e2))).1
  · intro w hw
    exact nomPath_mem_ext hq hx (mem_filter.1 hw).2.1
  · intro w hw
    have hQ := (mem_filter.1 hw).2.2
    rw [if_pos hQ, runW_eq_of_two_le (le_refl 2) (nomPath_mem_ext hq hx (mem_filter.1 hw).2.1)]
    simp
  · intro l _
    split_ifs
    · exact runW_nonneg hd _ _
    · exact le_rfl

/-! ### The path bound for slot words (I-51) -/

/-- A deleted site is unreachable: `G_S(y, z) = 0` for `z ∉ S`, `y ≠ z`. -/
lemma green_onSet_out {S : Finset V} {y z : V} (hz : z ∉ S) (hyz : y ≠ z) :
    green (onSet G S) d y z = 0 := by
  unfold green
  refine sum_eq_zero fun j _ => ?_
  unfold greenJ
  refine sum_eq_zero fun p hp => ?_
  rw [if_neg]
  intro hh
  obtain ⟨hlen, hsuf, -, hc⟩ := mem_spaths.1 hp
  cases p with
  | nil => simp at hh
  | cons a p' =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases p' with
    | nil =>
      have : [y] = [a] := hsuf.eq_of_length (by simp)
      simp at this; exact hyz this
    | cons b p'' => exact hz (List.isChain_cons_cons.1 hc).1.2.1

/-- Neighbourhoods in `G` or in `G[S]` give the same Green sums from a site of `S`. -/
lemma greenN_nbhd_onSet {S : Finset V} {y v : V} (hy : y ∈ S) (hv : v ∈ S) :
    greenN (onSet G S) d y (nbhd G v) = greenN (onSet G S) d y (nbhd (onSet G S) v) := by
  unfold greenN
  symm
  refine sum_subset (fun z hz => ?_) fun z hzG hzH => ?_
  · simp only [nbhd, mem_insert, SimpleGraph.mem_neighborFinset] at hz ⊢
    rcases hz with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  · have hzS : z ∉ S := by
      intro hzS
      apply hzH
      simp only [nbhd, mem_insert, SimpleGraph.mem_neighborFinset] at hzG ⊢
      rcases hzG with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hv, hzS⟩
    exact green_onSet_out hzS (fun h => hzS (h ▸ hy))

lemma sum_mul_nbW (g : V → ℝ) (l : List V) :
    ∑ z, g z * nbW G l z = (l.map fun v => ∑ z ∈ nbhd G v, g z).sum := by
  induction l with
  | nil => simp [nbW]
  | cons a l ih =>
    have h : ∀ z, nbW G (a :: l) z = (if z ∈ nbhd G a then 1 else 0) + nbW G l z := by
      intro z
      simp only [nbW, List.countP_cons, decide_eq_true_eq, Nat.cast_add]
      split_ifs <;> simp [add_comm]
    simp_rw [h, mul_add, sum_add_distrib, ih]
    simp [mul_ite, sum_ite_mem]

lemma profile_reverse (H : SimpleGraph V) [DecidableRel H.Adj] (l : List V) (y : V) :
    profile H d l.reverse y = profile H d l y := by
  simp only [profile_eq_chg, chg, List.map_reverse, List.sum_reverse]

/-- **Lemma 5.1 path bound, slot-word form (interface I-51).** For `d ≥ 2`, an injective port
numbering, an alive set `S ∋ x`, a start dart `(x, ι)` with predecessor `q` (`P.nbr x ι = some q`),
every `L ≥ 2 + log(n+2)`, `c₀ ≥ 0` and every `t`: the uniform mass of the simple-alive words whose
neighbourhood list `A = 1_{N[q]} + Σ_{i≤t} 1_{N[x_i]}` has `b_S(A) > pathConst d (c₀+2) L⁵ + cmax d`
is at most `e^{-c₀L⁴}`. -/
theorem pathBound_words (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hinj : ∀ v i j u, P.nbr v i = some u → P.nbr v j = some u → i = j)
    (hq : P.nbr x ι = some q) {S : Finset V} (hx : x ∈ S) {L c₀ : ℝ}
    (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) (t : ℕ) :
    ((d : ℝ) ^ t)⁻¹ * ((univ.filter fun w : Fin t → Fin d =>
        SimpleAlive P x ι q S t w ∧ ∃ y ∈ S, pathConst d * (c₀ + 2) * L ^ 5 + cmax d <
          ∑ z, green (onSet G S) d y z * nbW G (nomPath P x ι q t w) z).card : ℝ) ≤
      exp (-(c₀ * L ^ 4)) := by
  have hd1 : 1 ≤ d := by omega
  set S' := insert q S
  set H := onSet G S'
  set thr := pathConst d * (c₀ + 2) * L ^ 5 + cmax d
  have hdegH : ∀ v, H.degree v ≤ d + 1 := onSet_degree hdeg S'
  have hxq : x ≠ q := ((P.adj_iff x q).2 ⟨ι, hq⟩ : G.Adj x q).ne
  have hq0 : [x, q] ∈ SP H := by
    refine mem_SP.2 ⟨List.cons_ne_nil _ _, by simp [hxq], ?_⟩
    exact List.isChain_cons_cons.2 ⟨⟨(P.adj_iff x q).2 ⟨ι, hq⟩, mem_insert_of_mem hx,
      mem_insert_self _ _⟩, List.isChain_singleton q⟩
  let Q : List V → Prop := fun l => ∃ y, thr < profile H d l.reverse y
  -- the event in the blueprint's form implies `Q` of the path
  have hfilter : (univ.filter fun w : Fin t → Fin d =>
      SimpleAlive P x ι q S t w ∧ ∃ y ∈ S, thr <
        ∑ z, green (onSet G S) d y z * nbW G (nomPath P x ι q t w) z) ⊆
      univ.filter fun w => SimpleAlive P x ι q S t w ∧ Q (nomPath P x ι q t w) := by
    intro w hw
    rw [mem_filter] at hw ⊢
    obtain ⟨-, hSA, y, hyS, hy⟩ := hw
    refine ⟨mem_univ _, hSA, y, ?_⟩
    have hlS := nomPath_sub hq hx hSA
    set l := nomPath P x ι q t w
    have hyS' : y ∈ S' := mem_insert_of_mem hyS
    calc thr < ∑ z, green (onSet G S) d y z * nbW G l z := hy
      _ ≤ ∑ z, green H d y z * nbW G l z :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
            (green_onSet_anti (subset_insert q S) y z) (by unfold nbW; positivity)
      _ = (l.map fun v => ∑ z ∈ nbhd G v, green H d y z).sum := sum_mul_nbW _ l
      _ = (l.map fun v => nbCharge H d y v).sum := by
          congr 1
          refine List.map_congr_left fun v hv => ?_
          exact greenN_nbhd_onSet hyS' (hlS v hv)
      _ = profile H d l.reverse y := by
          rw [profile_reverse, profile_eq_chg]; rfl
  have hstep1 : ((d : ℝ) ^ t)⁻¹ * ((univ.filter fun w : Fin t → Fin d =>
      SimpleAlive P x ι q S t w ∧ ∃ y ∈ S, thr <
        ∑ z, green (onSet G S) d y z * nbW G (nomPath P x ι q t w) z).card : ℝ) ≤
      rawMass H d [x, q] t Q := by
    refine le_trans ?_ (words_le_rawMass hd1 hinj hq hx t Q)
    gcongr
  refine hstep1.trans ((rawMass_le_runProb hd1 hdegH hq0 t Q Q ?_).trans ?_)
  · intro l₁ hl₁ hQ s l hl
    obtain ⟨y, hy⟩ := hQ
    refine ⟨y, lt_of_lt_of_le hy ?_⟩
    have hdrop : l.drop s = l₁ := drop_of_mem_ext hl
    have hsplit : l = l.take s ++ l₁ := by
      conv_lhs => rw [← List.take_append_drop s l]
      rw [hdrop]
    rw [hsplit, List.reverse_append, profile_append]
    refine le_add_of_nonneg_right ?_
    rw [profile_eq_chg]
    exact chg_nonneg (fun z => nbCharge_nonneg y z) _
  · refine le_trans (runProb_mono hd1 hdegH hq0 ?_) (pathBound_pred hd hdegH hq0 hL hc₀)
    intro t' l _ ⟨y, hy⟩
    refine ⟨y, ?_⟩
    simpa [thr] using hy

/-- **I-51 with explicit constants**: `C₀ = 3·pathConst d + cmax d`, `K₀ = 5`, mass `e^{-L⁴}`. -/
theorem pathBound_words_I51 (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hinj : ∀ v i j u, P.nbr v i = some u → P.nbr v j = some u → i = j)
    (hq : P.nbr x ι = some q) {S : Finset V} (hx : x ∈ S) {L : ℝ}
    (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (t : ℕ) :
    ((d : ℝ) ^ t)⁻¹ * ((univ.filter fun w : Fin t → Fin d =>
        SimpleAlive P x ι q S t w ∧ ∃ y ∈ S, (3 * pathConst d + cmax d) * L ^ 5 <
          ∑ z, green (onSet G S) d y z * nbW G (nomPath P x ι q t w) z).card : ℝ) ≤
      exp (-(L ^ 4)) := by
  have h := pathBound_words hd hdeg hinj hq hx hL (c₀ := 1) (by norm_num) t
  rw [one_mul] at h
  refine le_trans ?_ h
  have hL1 : (1 : ℝ) ≤ L ^ 5 := one_le_pow₀ (by linarith [two_le_L hL])
  have hthr : pathConst d * (1 + 2) * L ^ 5 + cmax d ≤ (3 * pathConst d + cmax d) * L ^ 5 := by
    have := cmax_nonneg d
    nlinarith
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Nat.cast_le.2 (card_le_card fun w hw => ?_)
  rw [mem_filter] at hw ⊢
  obtain ⟨-, hSA, y, hyS, hy⟩ := hw
  exact ⟨mem_univ _, hSA, y, hyS, lt_of_le_of_lt hthr hy⟩

end CriticalCounting.Walks.Prop31.Geom
