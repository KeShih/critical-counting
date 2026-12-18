import CriticalCounting.Walks.Prop31.Away.Probe

/-!
# Away/ProbeSum: the hazard classes of a probe (B4.3.2, classes (1), (5), (6))

Lane L14 (paper §9.3, blueprint B4.3.2, review R-B4b). Paper (§9.3):

> A missing step or a repeat on the probe or the continuation costs `r_s(γ)`, with the actual
> incoming edge excluded from reversal. [...] If failure occurs at a neighbor erased earlier in a
> slot order, append the edge to the responsible pivot [...]. The appended step cannot reverse the
> preceding edge, since the responsible pivot departed by another slot. This costs at most a
> constant factor and gives the same classification.

Here `r_s(γ) = r(g, ·)` is L3's window hazard `Geom.hz` of the continuation state
`g = [y_s, y_{s-1}, …, y_0]` in the current graph `H = G[S_*]`.

## Results
* **`sum_C1_le`**: the mass of the first failures of class `C1` (missing slot, arrival outside
  `S_*`, repeat of the probe or of the continuation) is at most `r(g, R)`: for each live word the
  number of such slots is at most `d − |step_H(state)|`, and the hazard telescopes (`hz_eq_sum`).
* **`sum_C2_le`**: the mass of class `C2` (a fresh arrival adjacent to an earlier visited vertex)
  is at most `d · r(g, R + 1)`: appending the edge to that vertex gives a prefix-free family of
  nonreversing walks ending in a repeat, charged by `pf_le_hz`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
  CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry CriticalCounting.Walks.Prop31.Geom

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### Two general facts on families of walks -/

/-- Walks whose tail is simple but which contain a repeat form a prefix-free family. -/
lemma pfree_of_tail {F : Finset (List V)} (hF : ∀ f ∈ F, ¬ f.Nodup ∧ f.tail.Nodup) : PFree F := by
  intro f hf f' hf' hs
  cases f' with
  | nil => exact absurd (List.eq_nil_of_suffix_nil hs ▸ List.nodup_nil) (hF f hf).1
  | cons a f'' =>
    rcases List.suffix_cons_iff.1 hs with h | h
    · exact h
    · exact absurd ((hF _ hf').2.sublist h.sublist) (hF f hf).1

/-- Nonreversing walks from chains with a simple tail and no reversal at the head. -/
lemma nrw_of_chain {H : SimpleGraph V} {b : List V} (hb2 : 2 ≤ b.length) {F : Finset (List V)}
    (hF : ∀ f ∈ F, f.IsChain H.Adj ∧ f.tail.Nodup ∧ ∀ a c e rest, f = a :: c :: e :: rest → a ≠ e) :
    NRw H b F := by
  intro f hf u m hm hs
  obtain ⟨a, c, r, rfl⟩ := exists_two (hb2.trans hm.length_le)
  obtain ⟨hch, htl, hhd⟩ := hF f hf
  obtain ⟨pre, rfl⟩ := hs
  have hc2 := (List.isChain_append.1 hch).2.1
  refine ⟨a, c, r, rfl, (List.isChain_cons_cons.1 hc2).1.symm, ?_⟩
  cases pre with
  | nil => exact hhd u a c r rfl
  | cons x pre' =>
    have : (u :: a :: c :: r).Nodup := htl.sublist (by simp)
    intro h; subst h; simp at this

/-! ### The probe hypotheses -/

variable (P : PortNumbering G d)

section Bounds

variable {S Sst : Finset V} {y pr : V} {ι : Fin (d + 1)} {r : List V} {Pp : Finset V} {v : V}

/-- The step set of the probe state is indexed by the slots of class `¬ C1`. -/
lemma card_C1_le (hy : y ∈ S) (hpr : P.nbr y ι = some pr) (hprS : pr ∉ S) {t : ℕ} {w : Word d t}
    {s' : HState V d} (h : P.runF ⟨S, y, ι⟩ t w = some s') :
    (univ.filter fun k => C1 P S Sst y pr ι (y :: pr :: r) t w k).card +
      (step (Geom.onSet G Sst) (Lst P y pr ι (y :: pr :: r) t w)).card ≤ d := by
  obtain ⟨e, -, -, -, -, -, hL, hhead, ⟨c, r', hcr, hback⟩, -, -⟩ :=
    lst_data (r := r) P hy hpr hprS h
  set L := Lst P y pr ι (y :: pr :: r) t w
  have hcL : c ∈ L := by
    rw [hL]
    have : c ∈ e ++ [y, pr] := by rw [hcr]; simp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  have hsub : step (Geom.onSet G Sst) L ⊆ (univ.filter fun k =>
      ¬ C1 P S Sst y pr ι (y :: pr :: r) t w k).image (fun k => (P.slotNbr s' k).getD y :: L) := by
    intro l' hl'
    obtain ⟨a, p', u, hLa, hau, huL, rfl⟩ := mem_step.1 hl'
    have ha : a = s'.x := by
      have h1 : L.head? = some s'.x := by
        rw [hL]; cases e with
        | nil => simpa using hhead
        | cons x e' => simpa using hhead
      rw [hLa] at h1; simpa using h1
    subst ha
    obtain ⟨hGa, -, huS⟩ := hau
    obtain ⟨i, hi⟩ := (P.adj_iff _ _).1 hGa
    have hii : i ≠ s'.inc := by
      rintro rfl; rw [hback] at hi; cases hi; exact huL (hLa ▸ hcL)
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hii
    have hsk : P.slotNbr s' k = some u := by
      show P.nbr s'.x (s'.inc.succAbove k) = some u; rw [hk]; exact hi
    refine mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ _, ?_⟩, by rw [hsk, hLa]; rfl⟩
    rintro ⟨s'', h', hc1⟩
    rw [h] at h'; cases h'
    rcases hc1 with h0 | ⟨u', hu', hu''⟩
    · rw [hsk] at h0; cases h0
    · rw [hsk] at hu'; cases hu'
      rcases hu'' with h1 | h1
      · exact h1 huS
      · exact huL h1
  have h1 := (card_le_card hsub).trans card_image_le
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
    (fun k => C1 P S Sst y pr ι (y :: pr :: r) t w k)
  rw [card_univ, Fintype.card_fin] at h2
  omega

/-- **Class `C1` costs at most `r(g, R)`.** -/
theorem sum_C1_le (hd : 1 ≤ d) (hdeg : ∀ x, G.degree x ≤ d + 1) (hinj : PortInj P)
    (hSS : S ⊆ Sst) (hy : y ∈ S) (hpr : P.nbr y ι = some pr) (hprS : pr ∉ S)
    (hg : y :: pr :: r ∈ SP (Geom.onSet G Sst)) (hgS : ∀ z ∈ pr :: r, z ∉ S) (R : ℕ) :
    ∑ t ∈ range R, ∑ w : Word d t, ∑ k : Fin d,
        (if C1 P S Sst y pr ι (y :: pr :: r) t w k then ((d : ℝ)⁻¹) ^ (t + 1) else 0)
      ≤ hz (Geom.onSet G Sst) d (y :: pr :: r) R := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdegH := Geom.onSet_degree (G := G) hdeg Sst
  rw [hz_eq_sum hd (by simp)]
  refine sum_le_sum fun t _ => ?_
  set g := y :: pr :: r
  have hzero : ∀ w : Word d t, (P.runF ⟨S, y, ι⟩ t w).isSome = false →
      ∑ k : Fin d, (if C1 P S Sst y pr ι g t w k then ((d : ℝ)⁻¹) ^ (t + 1) else 0) = 0 := by
    intro w hw
    refine sum_eq_zero fun k _ => if_neg ?_
    rintro ⟨s', h, -⟩; rw [h] at hw; cases hw
  rw [← sum_filter_of_ne (p := fun w : Word d t => (P.runF ⟨S, y, ι⟩ t w).isSome = true)
    (fun w _ hw => by
      by_contra hc
      exact hw (hzero w (by simpa using hc)))]
  refine sum_le_sum_of_injOn' (fun w => Lst P y pr ι g t w) ?_ ?_ ?_ ?_
  · intro w hw w' hw' he
    obtain ⟨s₁, h₁⟩ := Option.isSome_iff_exists.1 (mem_filter.1 (mem_coe.1 hw)).2
    obtain ⟨s₂, h₂⟩ := Option.isSome_iff_exists.1 (mem_filter.1 (mem_coe.1 hw')).2
    obtain ⟨e, hn, -, -, -, -, hL, -⟩ := lst_data (r := r) P hy hpr hprS h₁
    obtain ⟨e', hn', -, -, -, -, hL', -⟩ := lst_data (r := r) P hy hpr hprS h₂
    simp only at he
    rw [hL, hL'] at he
    exact probe_inj P hinj hn hn' (List.append_cancel_right he)
  · intro w hw
    obtain ⟨s₁, h₁⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hw).2
    obtain ⟨e, -, he, hnd, hch, heS, hL, -⟩ := lst_data (r := r) P hy hpr hprS h₁
    rw [hL]
    exact probe_mem_ext hSS hg rfl hgS hy he hnd hch heS
  · intro w hw
    obtain ⟨s₁, h₁⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hw).2
    have hc := card_C1_le (Sst := Sst) (r := r) P hy hpr hprS h₁
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    set L := Lst P y pr ι g t w
    have hc' : ((univ.filter fun k => C1 P S Sst y pr ι g t w k).card : ℝ) ≤
        d - (step (Geom.onSet G Sst) L).card := by
      have : (((univ.filter fun k => C1 P S Sst y pr ι g t w k).card +
          (step (Geom.onSet G Sst) L).card : ℕ) : ℝ) ≤ d := by exact_mod_cast hc
      push_cast at this; linarith
    calc ((univ.filter fun k => C1 P S Sst y pr ι g t w k).card : ℝ) * ((d : ℝ)⁻¹) ^ (t + 1)
        ≤ (d - (step (Geom.onSet G Sst) L).card) * ((d : ℝ)⁻¹) ^ (t + 1) :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = ((d : ℝ) ^ t)⁻¹ * (1 - ((step (Geom.onSet G Sst) L).card : ℝ) / d) := by
          rw [inv_pow, pow_succ]; field_simp
  · intro l hl
    refine mul_nonneg (by positivity) ?_
    have := stopFactor_nonneg (d := d) hd hdegH (mem_SP_of_mem_ext hg hl)
    rwa [slots_two (by rw [length_of_mem_ext hl]; simp [g]; omega)] at this

lemma pow_inv_aux {x : ℝ} (hx : x ≠ 0) (t : ℕ) :
    (x⁻¹) ^ t * x⁻¹ = x * (x ^ (t + 1 + 1))⁻¹ := by
  rw [inv_pow]; field_simp; ring

/-- Vertices of a chain of `G[T]` with at least two entries lie in `T`. -/
lemma mem_of_chain {T : Finset V} : ∀ {l : List V}, l.IsChain (Geom.onSet G T).Adj →
    2 ≤ l.length → ∀ z ∈ l, z ∈ T
  | a :: b :: rest, h, _, z, hz => by
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.1 h
    rcases List.mem_cons.1 hz with rfl | hz'
    · exact hab.2.1
    · cases rest with
      | nil => simp at hz'; subst hz'; exact hab.2.2
      | cons c rest' => exact mem_of_chain hrest (by simp) z hz'

/-- The slot neighbour at a probe position (`y` if there is none). -/
def uAt (S : Finset V) (y : V) (ι : Fin (d + 1)) (a : Σ t, Word d t × Fin d) : V :=
  ((P.runF ⟨S, y, ι⟩ a.1 a.2.1).bind fun s' => P.slotNbr s' a.2.2).getD y

/-- The earlier visited vertex to which the edge is appended (class `C2`). -/
def cAt (S : Finset V) (y pr : V) (ι : Fin (d + 1)) (g : List V) (a : Σ t, Word d t × Fin d) :
    V :=
  if h : ∃ c ∈ (Lst P y pr ι g a.1 a.2.1).tail, G.Adj (uAt P S y ι a) c then h.choose else y

lemma uAt_eq {S : Finset V} {y : V} {ι : Fin (d + 1)} {a : Σ t, Word d t × Fin d}
    {s' : HState V d} {u : V} (h : P.runF ⟨S, y, ι⟩ a.1 a.2.1 = some s')
    (hk : P.slotNbr s' a.2.2 = some u) : uAt P S y ι a = u := by
  simp [uAt, h, hk]

/-- **Class `C2` costs at most `d · r(g, R + 1)`.** -/
theorem sum_C2_le (hd : 1 ≤ d) (hdeg : ∀ x, G.degree x ≤ d + 1) (hinj : PortInj P)
    (hSS : S ⊆ Sst) (hy : y ∈ S) (hpr : P.nbr y ι = some pr) (hprS : pr ∉ S)
    (hg : y :: pr :: r ∈ SP (Geom.onSet G Sst)) (hgS : ∀ z ∈ pr :: r, z ∉ S) (R : ℕ) :
    ∑ t ∈ range R, ∑ w : Word d t, ∑ k : Fin d,
        (if C2 P S Sst y pr ι (y :: pr :: r) t w k then ((d : ℝ)⁻¹) ^ (t + 1) else 0)
      ≤ d * hz (Geom.onSet G Sst) d (y :: pr :: r) (R + 1) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdegH := Geom.onSet_degree (G := G) hdeg Sst
  set g := y :: pr :: r with hgdef
  set H := Geom.onSet G Sst
  set Dom := (range R).sigma fun t => (univ : Finset (Word d t × Fin d))
  set Q : (Σ t, Word d t × Fin d) → Prop := fun a => C2 P S Sst y pr ι g a.1 a.2.1 a.2.2
  set φ : (Σ t, Word d t × Fin d) → List V := fun a =>
    cAt P S y pr ι g a :: uAt P S y ι a :: Lst P y pr ι g a.1 a.2.1
  have hLHS : ∑ t ∈ range R, ∑ w : Word d t, ∑ k : Fin d,
      (if C2 P S Sst y pr ι g t w k then ((d : ℝ)⁻¹) ^ (t + 1) else 0) =
      ∑ a ∈ Dom.filter Q, ((d : ℝ)⁻¹) ^ (a.1 + 1) := by
    rw [sum_filter, sum_sigma]
    refine sum_congr rfl fun t _ => ?_
    rw [← Fintype.sum_prod_type' (f := fun w k =>
      if C2 P S Sst y pr ι g t w k then ((d : ℝ)⁻¹) ^ (t + 1) else 0)]
  rw [hLHS]
  -- the data of a class-`C2` position
  have hdata : ∀ a ∈ Dom.filter Q, ∃ s' u e, P.runF ⟨S, y, ι⟩ a.1 a.2.1 = some s' ∧
      P.slotNbr s' a.2.2 = some u ∧ uAt P S y ι a = u ∧ a.1 < R ∧
      Geom.nomW P y ι pr a.1 a.2.1 = some ((s'.x, s'.inc), e ++ [y, pr]) ∧ e.length = a.1 ∧
      Lst P y pr ι g a.1 a.2.1 = e ++ g ∧ e ++ g ∈ ext H a.1 g ∧ u ∈ Sst ∧ u ∉ e ++ g ∧
      (e ++ g).head? = some s'.x ∧ cAt P S y pr ι g a ∈ (e ++ g).tail ∧
      G.Adj u (cAt P S y pr ι g a) := by
    intro a ha
    obtain ⟨haD, s', u, hrun, hk, huS, huL, c, hc, huc⟩ := mem_filter.1 ha
    obtain ⟨e, hn, he, hnd, hch, heS, hL, hhead, -⟩ := lst_data (r := r) P hy hpr hprS hrun
    have hu := uAt_eq P hrun hk
    have hex : ∃ c ∈ (Lst P y pr ι g a.1 a.2.1).tail, G.Adj (uAt P S y ι a) c :=
      ⟨c, hc, hu ▸ huc⟩
    have hcA : cAt P S y pr ι g a = hex.choose := by simp only [cAt, dif_pos hex]
    obtain ⟨hc1, hc2⟩ := hex.choose_spec
    refine ⟨s', u, e, hrun, hk, hu, (mem_range.1 (mem_sigma.1 haD).1), hn, he, hL,
      probe_mem_ext hSS hg rfl hgS hy he hnd hch heS, huS, hL ▸ huL, ?_, by rw [← hL, hcA]; exact hc1,
      by rw [hcA, ← hu]; exact hc2⟩
    cases e with
    | nil => simp at hhead; simp [g, hhead]
    | cons x e' => simpa using hhead
  refine (sum_le_sum_of_injOn' (g := fun f : List V => (d : ℝ) * ((d : ℝ) ^ (f.length - g.length))⁻¹)
    φ ?_ (fun a ha => mem_image_of_mem φ ha) ?_ ?_).trans ?_
  · -- injectivity
    rintro ⟨t, w, k⟩ ha ⟨t', w', k'⟩ ha' he
    obtain ⟨s₁, u₁, e₁, h₁, hk₁, hu₁, -, hn₁, hl₁, hL₁, -⟩ := hdata _ ha
    obtain ⟨s₂, u₂, e₂, h₂, hk₂, hu₂, -, hn₂, hl₂, hL₂, -⟩ := hdata _ ha'
    simp only [φ, List.cons.injEq] at he
    obtain ⟨-, hu, hL⟩ := he
    simp only at hL₁ hL₂ hu₁ hu₂ hl₁ hl₂ hL hu h₁ h₂ hk₁ hk₂ hn₁ hn₂
    rw [hL₁, hL₂] at hL
    have hee := List.append_cancel_right hL
    have htt : t = t' := by rw [← hl₁, ← hl₂, hee]
    subst htt
    have hww := probe_inj P hinj hn₁ hn₂ hee
    subst hww
    rw [h₁] at h₂; cases h₂
    rw [hu₁, hu₂] at hu; subst hu
    rw [slot_inj P hinj hk₁ hk₂]
  · -- weights
    intro a ha
    obtain ⟨s', u, e, -, -, -, -, -, hl, hL, -⟩ := hdata a ha
    simp only [φ, hL, List.length_cons, List.length_append, hl]
    rw [show a.1 + g.length + 1 + 1 - g.length = a.1 + 1 + 1 by omega]
    exact le_of_eq (pow_inv_aux hdR.ne' a.1)
  · intro f _; positivity
  · rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hdR.le
    refine pf_le_hz hd hdegH (R + 1) g hg (by simp [g]) _ ?_ ?_ ?_
    · intro f hf
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hf
      obtain ⟨s', u, e, -, -, hu, hR, -, hl, hL, -, -, -, -, hc, -⟩ := hdata a ha
      simp only [φ, hL]
      refine ⟨((List.suffix_append e g).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _),
        by simp [hl]; omega, ?_⟩
      intro hnd'
      exact (List.nodup_cons.1 hnd').1 (List.mem_cons_of_mem _ (List.mem_of_mem_tail hc))
    · refine pfree_of_tail fun f hf => ?_
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hf
      obtain ⟨s', u, e, -, -, hu, -, -, -, hL, hext, -, huL, -, hc, -⟩ := hdata a ha
      have hnd := (mem_SP.1 (mem_SP_of_mem_ext hg hext)).2.1
      simp only [φ, hL, List.tail_cons]
      refine ⟨?_, List.nodup_cons.2 ⟨hu ▸ huL, hnd⟩⟩
      intro hnd'
      exact (List.nodup_cons.1 hnd').1 (List.mem_cons_of_mem _ (List.mem_of_mem_tail hc))
    · refine nrw_of_chain (by simp [g]) fun f hf => ?_
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hf
      obtain ⟨s', u, e, hrun, hk, hu, -, -, -, hL, hext, huS, huL, hhead, hc, huc⟩ := hdata a ha
      obtain ⟨hne, hnd, hch⟩ := mem_SP.1 (mem_SP_of_mem_ext hg hext)
      have hlen : 2 ≤ (e ++ g).length := by simp [g]; omega
      obtain ⟨x0, x1, rest, hx⟩ := exists_two hlen
      have hx0 : x0 = s'.x := by rw [hx] at hhead; simpa using hhead
      have hsub := mem_of_chain hch hlen
      simp only [φ, hL]
      rw [hu]
      rw [hx] at hc hch hnd huL hsub ⊢
      subst hx0
      have hGu : G.Adj s'.x u := (P.adj_iff _ _).2 ⟨_, hk⟩
      refine ⟨List.isChain_cons_cons.2 ⟨⟨huc.symm, hsub _ (List.mem_of_mem_tail hc), huS⟩,
        List.isChain_cons_cons.2 ⟨⟨hGu.symm, huS, hsub _ (by simp)⟩, hch⟩⟩,
        List.nodup_cons.2 ⟨huL, hnd⟩, ?_⟩
      intro a' c' e' rest' h'
      simp only [List.cons.injEq] at h'
      obtain ⟨rfl, -, rfl, -⟩ := h'
      intro hce
      rw [List.tail_cons, hce] at hc
      exact (List.nodup_cons.1 hnd).1 hc

end Bounds

end CriticalCounting.Walks.Prop31.Away
