import CriticalCounting.Walks.Prop31.Away.Kraft
import CriticalCounting.Walks.Prop31.Scale.Path

/-!
# Away/ProbePath: the path of a live probe word

Lane L14 (paper §9.3, blueprint B4.3.2). Paper (§9.3):

> Otherwise probe the two real recursions from `y` for `R_0` steps. [...] On either recursion the
> remaining first failures have mass at most a constant times (eq:markers).

A probe is the true descent (`PortNumbering.runF`) from a directed state `⟨S, y, ι⟩` whose
predecessor `pr` (on port `ι`) is deleted. This file records what a live probe word of length `t`
looks like, in the language of L3's nominal chain `Geom.nomW`:

* `live_data`: the nominal list is `e ++ [y, pr]` with `|e| = t`, it is a simple adjacency chain,
  `e ⊆ S`, its head is the current vertex, the incoming port of the current state carries the
  second entry, the alive set is `S ∖ wErase`, and every erasure is a visited vertex
  `≠` the current one, or a neighbour of one.
* `probe_mem_ext`: with the continuation state `g = y :: pr :: …` (a simple path of the current
  graph `H = G[S_*]` whose entries after `y` are deleted), `e ++ g` is a simple `t`-step
  extension of `g` in `H` (the raw-walk state of the probe glued to the continuation).
* `probe_mem_spaths`: `e ++ [y]` is a simple path of length `t` from `y` in `G[T]` for `T ⊇ S`.
* `probe_inj`: live words are determined by `e` (injective ports).

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
  CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- The incoming port of the current dart of the nominal chain carries the previous vertex. -/
lemma nomW_back {x : V} {ι : Fin (d + 1)} {q : V} (hq : P.nbr x ι = some q) :
    ∀ (t : ℕ) (w : Fin t → Fin d) (s : (V × Fin (d + 1)) × List V),
      Geom.nomW P x ι q t w = some s → ∃ c r, s.2 = s.1.1 :: c :: r ∧ P.nbr s.1.1 s.1.2 = some c := by
  intro t
  induction t with
  | zero =>
    intro w s h
    simp only [Geom.nomW, Option.some.injEq] at h
    subst h
    exact ⟨q, [], rfl, hq⟩
  | succ t ih =>
    intro w s h
    obtain ⟨s₀, v, h0, hv, rfl⟩ := Geom.nomW_succ_eq_some h
    obtain ⟨c, r, hs₀, -⟩ := ih _ s₀ h0
    refine ⟨s₀.1.1, c :: r, by simp [hs₀], ?_⟩
    have hadj : G.Adj s₀.1.1 v := (P.adj_iff _ _).2 ⟨_, hv⟩
    exact P.nbr_backPort ((P.adj_iff v s₀.1.1).1 hadj.symm)

section Live

variable {S : Finset V} {y pr : V} {ι : Fin (d + 1)}

/-- **Data of a live probe word.** -/
theorem live_data (hy : y ∈ S) (hpr : P.nbr y ι = some pr) (hprS : pr ∉ S) {t : ℕ}
    {w : Word d t} {s' : HState V d} (h : P.runF ⟨S, y, ι⟩ t w = some s') :
    ∃ e : List V, Geom.nomW P y ι pr t w = some ((s'.x, s'.inc), e ++ [y, pr]) ∧
      e.length = t ∧ (e ++ [y, pr]).Nodup ∧ (e ++ [y, pr]).IsChain G.Adj ∧ (∀ z ∈ e, z ∈ S) ∧
      (e ++ [y]).head? = some s'.x ∧
      (∃ c r, e ++ [y, pr] = s'.x :: c :: r ∧ P.nbr s'.x s'.inc = some c) ∧
      s'.S = S \ wErase P (some (y, ι)) w ∧
      (∀ u ∈ wErase P (some (y, ι)) w, ∃ c ∈ (e ++ [y]).tail, c ∈ S ∧ (u = c ∨ G.Adj c u)) := by
  have hsome : (P.runF ⟨S, y, ι⟩ t w).isSome := by rw [h]; rfl
  have hL := (runF_isSome_iff P S y ι w).1 hsome
  have hrun := runF_of_live P hL
  rw [h] at hrun
  obtain ⟨β, hβ, hs'⟩ := Option.map_eq_some_iff.mp hrun.symm
  subst hs'
  obtain ⟨l, hl, hmem, -, -, -⟩ := nomW_drt P y ι pr hpr t w β hβ
  obtain ⟨hlen, hsuf, hch, hhead⟩ := Geom.nomW_spec hpr t w (β, l) hl
  have hSA := (simpleAlive_of_live P hpr hy hprS hL).1
  have hpath : Geom.nomPath P y ι pr t w = l := by simp [Geom.nomPath, hl]
  have hnd : l.Nodup := by rw [← hpath]; exact hSA.2.1
  obtain ⟨e, rfl⟩ := hsuf
  have he : e.length = t := by simp at hlen; omega
  -- vertices at positions `≤ t` are in `S`
  have hinS : ∀ i, i ≤ t → ∃ v, vtx P (some (y, ι)) w i = some v ∧ v ∈ S := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨y, rfl, hy⟩
    · obtain ⟨b, hb, hbS, -⟩ := hL (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hb
      exact ⟨b.1, by simp [vtx, hb], hbS⟩
  have heS : ∀ z ∈ e, z ∈ S := by
    intro z hz
    have hz' : z ∈ e ++ [y, pr] := List.mem_append_left _ hz
    rcases (hmem z).1 hz' with rfl | ⟨i, hi, hiv⟩
    · exfalso
      have := List.nodup_append.1 hnd
      exact this.2.2 z hz z (by simp) rfl
    · obtain ⟨v, hv, hvS⟩ := hinS i hi
      rw [hiv] at hv; cases hv; exact hvS
  refine ⟨e, hl, he, hnd, hch, heS, ?_, ?_, rfl, ?_⟩
  · cases e with
    | nil => simp at hhead ⊢; exact hhead
    | cons a e' => simpa using hhead
  · obtain ⟨c, r, h1, h2⟩ := nomW_back P hpr t w _ hl
    exact ⟨c, r, h1, h2⟩
  · intro u hu
    obtain ⟨i, hit, hui⟩ := (mem_erUp P).1 hu
    obtain ⟨bi, hbi⟩ := Option.isSome_iff_exists.1 (Live.drt_isSome P hL i)
    rw [stepEr_of_lt P _ w hit, hbi] at hui
    have hvi : vtx P (some (y, ι)) w i = some bi.1 := by simp [vtx, hbi]
    obtain ⟨v, hv, hvS⟩ := hinS i hit.le
    rw [hvi] at hv; cases hv
    have hcl : bi.1 ∈ e ++ [y, pr] := (hmem bi.1).2 (Or.inr ⟨i, hit.le, hvi⟩)
    have hne_head : (e ++ [y, pr]).head? ≠ some bi.1 := by
      rw [hhead]
      intro hh
      have hvt : vtx P (some (y, ι)) w t = some β.1 := by simp [vtx, hβ]
      exact Live.vtx_ne P hL hit le_rfl (by rw [hvi]; rfl) (by rw [hvi, hvt, hh])
    have hcpr : bi.1 ≠ pr := fun h => hprS (h ▸ hvS)
    refine ⟨bi.1, ?_, hvS, ?_⟩
    · have hc' : bi.1 ∈ e ++ [y] := by
        have : e ++ [y, pr] = (e ++ [y]) ++ [pr] := by simp
        rw [this, List.mem_append] at hcl
        rcases hcl with h | h
        · exact h
        · simp at h; exact absurd h hcpr
      cases hey : e ++ [y] with
      | nil => simp at hey
      | cons a tl =>
        rw [hey] at hc'
        simp only [List.tail_cons]
        rcases List.mem_cons.1 hc' with h | h
        · exfalso; apply hne_head
          have : e ++ [y, pr] = a :: (tl ++ [pr]) := by
            rw [show e ++ [y, pr] = (e ++ [y]) ++ [pr] by simp, hey]; rfl
          rw [this, h]; rfl
        · exact h
    · rcases (mem_er P).1 hui with h | ⟨k', -, hk'⟩
      · exact Or.inl h
      · exact Or.inr ((P.adj_iff _ _).2 ⟨_, hk'⟩)

/-- The probe's raw state glued to the continuation state is a simple extension in `G[S_*]`. -/
theorem probe_mem_ext {Sst : Finset V} (hSS : S ⊆ Sst) {g : List V}
    (hg : g ∈ SP (Geom.onSet G Sst)) {r : List V} (hgy : g = y :: pr :: r)
    (hgS : ∀ z ∈ g.tail, z ∉ S) (hy : y ∈ S) {e : List V} {t : ℕ} (he : e.length = t)
    (hnd : (e ++ [y, pr]).Nodup) (hch : (e ++ [y, pr]).IsChain G.Adj) (heS : ∀ z ∈ e, z ∈ S) :
    e ++ g ∈ ext (Geom.onSet G Sst) t g := by
  obtain ⟨hgne, hgnd, hgc⟩ := mem_SP.1 hg
  rw [mem_ext hgne hgnd hgc]
  refine ⟨by simp [he], List.suffix_append _ _, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨(List.nodup_append.1 hnd).1, hgnd, fun a ha b hb hab => ?_⟩
    subst hab
    rw [hgy] at hb
    rcases List.mem_cons.1 hb with h | h
    · exact (List.nodup_append.1 hnd).2.2 a ha a (by simp [h]) rfl
    · exact hgS a (by rw [hgy]; exact h) (heS a ha)
  · rw [hgy] at hgc ⊢
    have h1 : (e ++ [y, pr]).IsChain G.Adj := hch
    rw [List.isChain_append_cons_cons] at h1 ⊢
    obtain ⟨hcy, -, -⟩ := h1
    obtain ⟨hyp, hrest⟩ := List.isChain_cons_cons.1 hgc
    refine ⟨hcy.imp_of_mem_imp fun a b ha hb hab => ⟨hab, ?_, ?_⟩, hyp, hrest⟩
    · rcases List.mem_append.1 ha with h | h
      · exact hSS (heS a h)
      · simp at h; subst h; exact hSS hy
    · rcases List.mem_append.1 hb with h | h
      · exact hSS (heS b h)
      · simp at h; subst h; exact hSS hy

/-- The probe path `e ++ [y]` is a simple path of length `t` from `y` in `G[T]`, `T ⊇ S`. -/
theorem probe_mem_spaths {T : Finset V} (hST : S ⊆ T) (hy : y ∈ S) {e : List V} {t : ℕ}
    (he : e.length = t) (hnd : (e ++ [y, pr]).Nodup) (hch : (e ++ [y, pr]).IsChain G.Adj)
    (heS : ∀ z ∈ e, z ∈ S) : e ++ [y] ∈ spaths (Geom.onSet G T) t y := by
  rw [mem_spaths]
  have hnd' : (e ++ [y]).Nodup := hnd.sublist (by simp)
  have h1 : (e ++ [y, pr]).IsChain G.Adj := hch
  rw [List.isChain_append_cons_cons] at h1
  refine ⟨by simp [he], List.suffix_append _ _, hnd', ?_⟩
  refine h1.1.imp_of_mem_imp fun a b ha hb hab => ⟨hab, ?_, ?_⟩
  · rcases List.mem_append.1 ha with h | h
    · exact hST (heS a h)
    · simp at h; subst h; exact hST hy
  · rcases List.mem_append.1 hb with h | h
    · exact hST (heS b h)
    · simp at h; subst h; exact hST hy

/-- **Live probe words are determined by their path.** -/
theorem probe_inj (hinj : PortInj P) {t : ℕ} {w w' : Word d t} {s₁ s₂ : (V × Fin (d + 1))}
    {e e' : List V} (h : Geom.nomW P y ι pr t w = some (s₁, e ++ [y, pr]))
    (h' : Geom.nomW P y ι pr t w' = some (s₂, e' ++ [y, pr])) (hee : e = e') : w = w' :=
  (Geom.nomW_inj hinj t w w' _ _ h h' (by simp [hee])).1

end Live

end CriticalCounting.Walks.Prop31.Away
