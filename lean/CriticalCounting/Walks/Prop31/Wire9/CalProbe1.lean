import CriticalCounting.Walks.Prop31.Wire9.OneWordRB

/-!
# Walks Prop 3.1, lane L17 (Wire9): the reversed path of a live continuation word

Blueprint B4.3.2 ("before death the probe is a vertex-simple path [...] starting with the
nonreverse slots of the dart `(y_{s−1} → y_s)`"), B4.3.5 (`r_s(γ)` is the hazard of the state
`[y_s, …, y_0]`). Lane L14's `probe_le` needs, at the continuation node `s ≥ 1`, the state
`g = y :: pr :: r` (L14's `gOf`) to be a simple path of `G[S_*]` whose tail is erased, with
`P.nbr y ι = some pr`; the earlier sites cover the continuation's erasures (`erUp_cover`).

## Main statement
* **`gdata`**: for a word `w` of length `s ≥ 1` live from `⟨S, x, ι⟩` (`x ∈ S`, predecessor
  `q ∉ S`) with final state `s'`: `eOf ++ [x] = s'.x :: c' :: r`, `P.nbr s'.x s'.inc = some c'`,
  the list is in `SP (G[T])` for `S ⊆ T`, every vertex of `c' :: r` is erased by `w`, and every
  departing vertex of `w` lies in `c' :: r`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
  CriticalCounting.Walks.Prop31.Away CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- **The reversed path of a live word.** -/
theorem gdata {S T : Finset V} (hST : S ⊆ T) {x q : V} {ι : Fin (d + 1)} (hx : x ∈ S)
    (hq : P.nbr x ι = some q) (hqS : q ∉ S) {s : ℕ} (hs : 1 ≤ s) {w : Word d s}
    {s' : HState V d} (h : P.runF ⟨S, x, ι⟩ s w = some s') :
    ∃ c' r, eOf P x q ι s w ++ [x] = s'.x :: c' :: r ∧ P.nbr s'.x s'.inc = some c' ∧
      s'.x :: c' :: r ∈ SP (Geom.onSet G T) ∧
      (∀ z ∈ c' :: r, z ∈ erUp P (some (x, ι)) w s) ∧
      (∀ i < s, ∀ b : Dart V d, drt P (some (x, ι)) w i = some b → b.1 ∈ c' :: r) := by
  obtain ⟨e, hnom, he, hnd, hch, heS, hhead, ⟨c, r', hback, hnb⟩, -, -⟩ := live_data P hx hq hqS h
  have hsome : (P.runF ⟨S, x, ι⟩ s w).isSome := by rw [h]; rfl
  have hL := (runF_isSome_iff P S x ι w).1 hsome
  have hrun := runF_of_live P hL
  rw [h] at hrun
  obtain ⟨β, hβ, hs'⟩ := Option.map_eq_some_iff.mp hrun.symm
  subst hs'
  simp only at hnb hhead hback ⊢
  obtain ⟨l, hl, hmem, -, -, -⟩ := nomW_drt P x ι q hq s w β hβ
  rw [hnom] at hl
  simp only [Option.some.injEq, Prod.mk.injEq] at hl
  have hl' : l = e ++ [x, q] := hl.2.symm
  subst hl'
  rw [eOf_eq P hnom he]
  -- the shape of `e ++ [x]`
  obtain ⟨a, e', rfl⟩ : ∃ a e', e = a :: e' := by
    rcases e with _ | ⟨a, e'⟩
    · simp at he; omega
    · exact ⟨a, e', rfl⟩
  have ha : a = β.1 := by simpa using hhead
  subst ha
  have hc : (e' ++ [x]) = c :: (e' ++ [x]).tail := by
    have h1 : e' ++ [x, q] = c :: r' := by simpa using hback
    rcases e' with _ | ⟨b, e''⟩
    · simp at h1 ⊢; exact h1.1
    · simp at h1 ⊢; exact h1.1
  have hnd1 : β.1 ∉ e' ++ [x, q] := (List.nodup_cons.1 (by simpa [List.cons_append] using hnd)).1
  have hnd2 : q ∉ β.1 :: (e' ++ [x]) := by
    have h := hnd
    rw [show (β.1 :: e') ++ [x, q] = (β.1 :: (e' ++ [x])) ++ [q] by simp] at h
    intro hm
    exact (List.nodup_append.1 h).2.2 q hm q (by simp) rfl
  refine ⟨c, (e' ++ [x]).tail, by rw [List.cons_append]; exact congrArg _ hc, hnb, ?_, ?_, ?_⟩
  · -- simple path of `G[T]`
    have hsp := probe_mem_spaths hST hx he hnd hch heS
    rw [List.cons_append, hc] at hsp
    exact (mem_spaths_iff_SP.1 hsp).1
  · -- the tail is erased
    intro z hz
    rw [← hc] at hz
    have hzl : z ∈ (β.1 :: e') ++ [x, q] := by
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at hz ⊢
      tauto
    have hz' : z ∈ e' ++ [x, q] := by
      simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hz ⊢
      tauto
    have hzx : z ≠ β.1 := fun e0 => hnd1 (e0 ▸ hz')
    obtain hzq | ⟨i, hi, hvi⟩ := (hmem z).1 hzl
    · subst hzq
      exact absurd (List.mem_cons_of_mem _ hz) hnd2
    · have his : i ≠ s := by
        intro his; subst his
        simp [vtx, hβ] at hvi; exact hzx hvi.symm
      have hilt : i < s := lt_of_le_of_ne hi his
      rw [mem_erUp]
      refine ⟨i, hilt, ?_⟩
      rw [stepEr_of_lt P _ w hilt]
      rcases hd : drt P (some (x, ι)) w i with _ | b
      · simp [vtx, hd] at hvi
      · simp only [vtx, hd, Option.map_some, Option.some.injEq] at hvi
        subst hvi
        exact mem_er_self P b _
  · -- departing vertices are in the tail
    intro i hi b hb
    have hbl : b.1 ∈ (β.1 :: e') ++ [x, q] := (hmem b.1).2 (Or.inr ⟨i, hi.le, by simp [vtx, hb]⟩)
    have hbS : b.1 ∈ S := by
      rcases i with _ | i
      · simp only [drt_zero, Option.some.injEq] at hb; subst hb; exact hx
      · obtain ⟨y, hy, hyS, -⟩ := hL i (by omega)
        rw [hb] at hy; cases hy; exact hyS
    have hbq : b.1 ≠ q := fun h => hqS (h ▸ hbS)
    have hbx : b.1 ≠ β.1 := by
      have := Live.vtx_ne P hL hi le_rfl (by simp [vtx, hb])
      simp only [vtx, hb, hβ, Option.map_some, ne_eq, Option.some.injEq] at this
      exact this
    rw [← hc]
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hbl ⊢
    rcases hbl with h1 | h1 | h1 | h1
    · exact absurd h1 hbx
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd h1 hbq

end CriticalCounting.Walks.Prop31.Wire9
