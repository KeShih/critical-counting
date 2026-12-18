import CriticalCounting.Walks.Prop31.Concrete8.Hitting

/-!
# Concrete8/CutProb: the auxiliary cutoff is reached with probability `≤ (N+1) e^{-c₀L⁴}`

Lane L15. Blueprint B3 **§1.4** and **I-51(b)**:

> **Auxiliary cutoff** (§7): a descent started at a row `p_0` is stopped at the first row `q`
> (retained) at which the list `(N[v_r])_{p_0 ⪯ r ⪯ q}` has `b > 2S`. … By I-51(b) the raw
> probability (from `p_0`) of reaching a cutoff row is `≤ e^{-10L⁴}`.
>
> **I-51 (Lemma 5.1)** (b) path bound: for a raw nonreversing walk from any directed start, stopped
> before death or the first repeat, the list `A` of closed neighbourhoods has `b(A) ≤ S` except on
> raw mass `e^{-10L⁴}`.

Here the list of the rows up to `y` is `rowList P st y` (L15 `Defs`), its cost is measured by
L5's `AccLe G d S_*`, and the exceptional mass comes from L3's `Geom.pathBound_words` applied at
the directed start reached by `y` (its predecessor is dead, so live continuation words are
simple-alive: L9's `Join.tree_simpleAlive`).

## Main statements
* `rowList_snoc`, `rowList_append_prefix`, `nbW_rowList_take_le` (the list grows along the path);
  `cutAt_mono` (in the threshold), `cutAt_of_take` (cut prefixes stay cut).
* `nbW_rowList_append_le` (**tail bound**): for `runL P st y = some sy`,
  `nbW(rows of y x) ≤ nbW(rows of y) + nbW(rows of x from sy)`; `rowList_ofFn` (rows of a live slot
  word = its reversed vertex list) and `nbW_rowList_le_nomPath` (`≤ nbW (nomPath …)`).
* **`cp_cut_le`**: if `y` is live (state `sy`), the rows up to `y` cost `≤ c₁`, and the L3 threshold
  `pathConst d (c₀+2) L⁵ + cmax d ≤ c − c₁`, then `cp n (Cut P st S_* c) y ≤ (n − |y| + 1) e^{-c₀L⁴}`.

## Deviations
* The factor is `(n − |y| + 1)` (union over the lengths of the continuation), i.e. the I-51(b) mass
  per length times the number of lengths.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Glue
open CriticalCounting.Walks.Prop31.Scale Transport

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-! ### The list of rows -/

lemma nbW_append (a b : List V) (z : V) :
    Geom.nbW G (a ++ b) z = Geom.nbW G a z + Geom.nbW G b z := by
  simp [Geom.nbW, List.countP_append]

lemma nbW_nonneg (a : List V) (z : V) : 0 ≤ Geom.nbW G a z := by
  unfold Geom.nbW; positivity

lemma rowList_snoc (st : HState V d) (l : List (Fin d)) (a : Fin d) :
    rowList P st (l ++ [a]) = rowList P st l ++ (rowV P st (l ++ [a])).toList := by
  unfold rowList
  rw [show (l ++ [a]).length + 1 = (l.length + 1) + 1 by simp, List.range_succ,
    List.filterMap_append]
  congr 1
  · refine List.filterMap_congr fun k hk => ?_
    rw [List.take_append_of_le_length (by simpa [Nat.lt_succ_iff] using hk)]
  · simp only [List.filterMap_cons, List.filterMap_nil]
    rw [List.take_of_length_le (by simp)]
    cases rowV P st (l ++ [a]) <;> rfl

@[simp] lemma rowList_nil (st : HState V d) : rowList P st [] = [st.x] := by
  simp [rowList, rowV]

/-- The list of rows of `l` is a prefix of that of `l ++ l'`. -/
lemma rowList_append_prefix (st : HState V d) (l : List (Fin d)) :
    ∀ l' : List (Fin d), rowList P st l <+: rowList P st (l ++ l') := by
  intro l'
  induction l' using List.reverseRecOn with
  | nil => simp
  | append_singleton l' a ih =>
    rw [← List.append_assoc, rowList_snoc]
    exact ih.trans (List.prefix_append _ _)

lemma nbW_rowList_take_le (st : HState V d) (y : List (Fin d)) (k : ℕ) (z : V) :
    Geom.nbW G (rowList P st (y.take k)) z ≤ Geom.nbW G (rowList P st y) z := by
  have h := (rowList_append_prefix P st (y.take k) (y.drop k)).sublist.countP_le
    (p := fun v => decide (z ∈ HardCore.Geometry.nbhd G v))
  rw [List.take_append_drop] at h
  unfold Geom.nbW
  exact_mod_cast h

lemma cutAt_mono (st : HState V d) (Sst : Finset V) {c c' : ℝ} (hcc : c ≤ c')
    {y : List (Fin d)} (h : CutAt P st Sst c' y) : CutAt P st Sst c y :=
  fun hA => h (hA.mono (fun _ => le_rfl) hcc)

lemma cutAt_of_take (st : HState V d) (Sst : Finset V) (c : ℝ) {y : List (Fin d)} {k : ℕ}
    (h : CutAt P st Sst c (y.take k)) : CutAt P st Sst c y :=
  fun hA => h (hA.mono (fun z => nbW_rowList_take_le P st y k z) le_rfl)

/-! ### The tail bound -/

/-- **Tail bound**: the rows of `y x` are the rows of `y` and the rows of `x` from `sy`
(the latter list repeats the vertex of `sy`). -/
lemma nbW_rowList_append_le {st sy : HState V d} {y : List (Fin d)}
    (hy : runL P st y = some sy) (l : List (Fin d)) (z : V) :
    Geom.nbW G (rowList P st (y ++ l)) z ≤
      Geom.nbW G (rowList P st y) z + Geom.nbW G (rowList P sy l) z := by
  have key : ∀ l : List (Fin d), Geom.nbW G (rowList P st (y ++ l)) z +
      Geom.nbW G (rowList P sy []) z =
      Geom.nbW G (rowList P st y) z + Geom.nbW G (rowList P sy l) z := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l a ih =>
      rw [← List.append_assoc, rowList_snoc, rowList_snoc, nbW_append, nbW_append,
        List.append_assoc, rowV_append P hy]
      linarith
  have := key l
  have h0 := nbW_nonneg (G := G) (rowList P sy []) z
  linarith

/-- The rows of a live slot word are its reversed vertex list (L9's `vlist`). -/
lemma rowList_ofFn (s : HState V d) : ∀ {t : ℕ} {w : Fin t → Fin d}, Join.Live P s t w →
    rowList P s (List.ofFn w) = (Join.vlist P s t w).reverse
  | 0, w, _ => by simp [Join.vlist]
  | t + 1, w, h => by
    have e : List.ofFn w = List.ofFn (Fin.init w) ++ [w (Fin.last t)] := by
      rw [List.ofFn_succ', List.concat_eq_append]; rfl
    rw [e, rowList_snoc, ← e, rowList_ofFn s (Join.live_init h), Join.vlist_succ,
      List.reverse_cons]
    congr 1
    simp only [rowV, runL_ofFn P s (t + 1) w, Join.runF_eq_some_stOf h, Option.map_some]
    rfl

/-- The rows of a live continuation word cost at most its nominal list (L3's `nomPath`). -/
lemma nbW_rowList_le_nomPath {s : HState V d} {q : V} (hq : P.nbr s.x s.inc = some q)
    (hqS : q ∉ s.S) {t : ℕ} {w : Fin t → Fin d} (h : Join.Live P s t w) (z : V) :
    Geom.nbW G (rowList P s (List.ofFn w)) z ≤ Geom.nbW G (Geom.nomPath P s.x s.inc q t w) z := by
  have h' : Join.Live P ⟨s.S, s.x, s.inc⟩ t w := h
  rw [rowList_ofFn P s h, (Join.tree_simpleAlive hq hqS h').2, nbW_append]
  have : Geom.nbW G (Join.vlist P s t w).reverse z = Geom.nbW G (Join.vlist P s t w) z := by
    simp [Geom.nbW, List.countP_reverse]
  rw [this]
  have := nbW_nonneg (G := G) [q] z
  linarith

/-! ### The cutoff probability -/

lemma simpleAlive_mono {x q : V} {ι : Fin (d + 1)} {S S' : Finset V} (hSS : S ⊆ S') {t : ℕ}
    {w : Fin t → Fin d} (h : Geom.SimpleAlive P x ι q S t w) : Geom.SimpleAlive P x ι q S' t w :=
  ⟨h.1, h.2.1, fun v hv => hSS (h.2.2 v hv)⟩

/-- A bad continuation word of length `k` from `sy`: live, with nominal list cost `> thr`. -/
def CutW (Sst : Finset V) (sy : HState V d) (q : V) (thr : ℝ) (k : ℕ) (l : List (Fin d)) :
    Prop :=
  ∃ x' : Fin k → Fin d, List.ofFn x' = l ∧ Join.Live P sy k x' ∧
    ¬ AccLe G d Sst (Geom.nbW G (Geom.nomPath P sy.x sy.inc q k x')) thr

/-- **The auxiliary cutoff (B3 §1.4, I-51(b))**: from a live row `y` whose list costs `≤ c₁`, the
probability that some later row has list cost `> c` is at most `(n − |y| + 1) e^{-c₀L⁴}`, provided
`c − c₁` is at least L3's path-bound threshold. -/
theorem cp_cut_le (hd : 2 ≤ d) (hinj : PortInj P) {st sy : HState V d} {u₀ : V}
    (hst : P.Good st) (hu : P.nbr st.x st.inc = some u₀) {Sst : Finset V} (hstS : st.S ⊆ Sst)
    {n : ℕ} {y : List (Fin d)} (hy : runL P st y = some sy) {c₁ c L c₀ : ℝ}
    (hc₁ : AccLe G d Sst (Geom.nbW G (rowList P st y)) c₁)
    (hthr : Geom.pathConst d * (c₀ + 2) * L ^ 5 + Geom.cmax d ≤ c - c₁)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) :
    cp n (Cut P st Sst c) y ≤ ((n - y.length : ℕ) + 1 : ℝ) * Real.exp (-(c₀ * L ^ 4)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨thr, hthr_def⟩ : ∃ t : ℝ, t = Geom.pathConst d * (c₀ + 2) * L ^ 5 + Geom.cmax d :=
    ⟨_, rfl⟩
  rw [← hthr_def] at hthr
  have hL0 : 0 ≤ L := by
    have := Real.log_nonneg (by have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; linarith :
      (1 : ℝ) ≤ (Fintype.card V : ℝ) + 2)
    linarith
  have hthr0 : 0 ≤ thr := by
    have := (Geom.pathConst_pos d).le; have := Geom.cmax_nonneg d; rw [hthr_def]; positivity
  have hcc : c₁ ≤ c := by linarith
  -- the predecessor of the row `y`
  have hgy := runL_good P hst hy
  obtain ⟨q, hq⟩ : ∃ q, P.nbr sy.x sy.inc = some q := by
    rcases runL_pred P hst hy with h | ⟨u, -, hn⟩
    · subst h; exact ⟨u₀, hu⟩
    · exact ⟨u, hn⟩
  have hqS : q ∉ sy.S := hgy.2 q hq
  have hsyS : sy.S ⊆ Sst := (runL_subset P hy).trans hstS
  -- the prefix union bound with the bad continuation words
  have h1 := cp_le_prefix (n := n) (F := Cut P st Sst c) (y := y)
    (B := CutW P Sst sy q thr) (fun x _ hC => by
    obtain ⟨k, hk, hlive, hcut⟩ := hC
    by_cases hky : k ≤ y.length
    · exfalso
      rw [List.take_append_of_le_length hky] at hcut
      exact hcut (hc₁.mono (fun z => nbW_rowList_take_le P st y k z) hcc)
    push Not at hky
    have hk0 : k - y.length ≤ x.length := by simp at hk; omega
    refine ⟨k - y.length, hk0, ?_⟩
    set l := x.take (k - y.length) with hl
    have hlen : l.length = k - y.length := by rw [hl, List.length_take]; omega
    have e : List.ofFn (fun i => l.get (Fin.cast hlen.symm i)) = l :=
      (List.ofFn_congr hlen l.get).symm.trans (List.ofFn_get l)
    rw [take_append_ge hky.le, ← hl] at hlive hcut
    have hL' : Join.Live P sy (k - y.length) (fun i => l.get (Fin.cast hlen.symm i)) := by
      unfold Join.Live
      rw [← runL_ofFn P sy, e]
      simpa [rowV, runL_append, hy] using hlive
    refine ⟨fun i => l.get (Fin.cast hlen.symm i), e, hL', fun hA => ?_⟩
    apply hcut
    have hrow := nbW_rowList_le_nomPath P hq hqS hL'
    rw [e] at hrow
    have hA' := hc₁.add (hA.mono (fun _ => le_rfl) hthr)
    refine hA'.mono (fun z => ?_) (by linarith)
    exact (nbW_rowList_append_le P hy l z).trans (by linarith [hrow z]))
  refine h1.trans ?_
  -- each length contributes at most `e^{-c₀L⁴}`
  have hterm : ∀ k, ((d : ℝ) ^ k)⁻¹ *
      ((univ.filter fun x' : Fin k → Fin d => CutW P Sst sy q thr k (List.ofFn x')).card : ℝ) ≤
      Real.exp (-(c₀ * L ^ 4)) := by
    intro k
    rw [hthr_def] at *
    refine le_trans ?_ (Geom.pathBound_words hd (HardCore.Walk.degree_le_of_portNumbering P) hinj
      hq (hsyS hgy.1) hL hc₀ k)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Nat.cast_le.mpr (card_le_card fun x' hx => ?_)
    obtain ⟨x'', he, hlv, hnot⟩ := (mem_filter.mp hx).2
    obtain rfl : x'' = x' := List.ofFn_injective he
    have hlv' : Join.Live P ⟨sy.S, sy.x, sy.inc⟩ k x'' := hlv
    refine mem_filter.mpr ⟨mem_univ _, simpleAlive_mono P hsyS
      (Join.tree_simpleAlive hq hqS hlv').1, ?_⟩
    unfold AccLe at hnot
    push Not at hnot
    obtain ⟨x0, hx0, hlt⟩ := hnot
    exact ⟨x0, hx0, hlt⟩
  calc ∑ k ∈ range (n - y.length + 1), ((d : ℝ) ^ k)⁻¹ *
        ((univ.filter fun x' : Fin k → Fin d => CutW P Sst sy q thr k (List.ofFn x')).card : ℝ)
      ≤ ∑ _k ∈ range (n - y.length + 1), Real.exp (-(c₀ * L ^ 4)) := sum_le_sum fun k _ => hterm k
    _ = ((n - y.length : ℕ) + 1 : ℝ) * Real.exp (-(c₀ * L ^ 4)) := by
        simp

end CriticalCounting.Walks.Prop31.Concrete8
