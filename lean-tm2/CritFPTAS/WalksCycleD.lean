import CritFPTAS.WalksCycleB

/-!
# walks.md (19): charging cycles to the first failure of the stopped walk

Source: `proof/walks.md` §2.2 (lines 164–179), `paper/parts/green.tex` §`sec:cycleproof`.

The stopped walk from a vertex start at `a` is encoded by its live prefixes `l ∈ liveSet G a`
(newest vertex first) with probabilities `π(l) = liveWt d l`; `disp G d l` is the probability that
the display is exactly `l`. At a live prefix `l = X_i :: …` split `D(X_i) = U_i + V_i` according as a
cycle avoids or uses the incoming edge (`Vc`, `U_le`).

* `SV_le`: `E Σ V_i ≤ (2 E Σ D(X_i) - E Σ V_i)/d` (a cycle avoiding the incoming edge offers two
  departures along it, one using it offers one).
* `avoid_le`: cycles meeting the prefix only at `X_i`: following the cycle gives a first failure
  (repeat of `X_i`); these cost at most `(d+1)/d` in total.
* `meet_le_two_good`, `meet_good_le`: for any other cycle follow the shorter arc from `X_i` to the
  first earlier site `w`; the complementary arc is a simple path `w → X_i` of length at least the arc
  length `T - i`, whence the Green tail `G_{[T-i,∞)}(w, X_i)`.
* `cycle_main`: combining with (20) (`sum_tail_le`), Jensen and (18) (`sum_green_Hc_le`):
  `F(a) ≤ K₁ + K₂ √F(a)` for `F(a) = Σ_v G(a,v) D(v)`.
-/

namespace CritFPTAS
namespace Walks

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-! ### The cycles through the incoming edge -/

/-- `V_i`: the cycles through `X_i` using the incoming edge `X_{i-1}X_i` (`0` at the start). -/
noncomputable def Vc (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : List V → ℝ
  | x :: p :: _ => (d : ℝ)⁻¹ * greenTail G d 2 p x
  | _ => 0

lemma Vc_nonneg (l : List V) : 0 ≤ Vc G d l := by
  match l with
  | [] => simp [Vc]
  | [x] => simp [Vc]
  | x :: p :: r => exact mul_nonneg (by positivity) (greenTail_nonneg G d 2 p x)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma live_tail' {a x : V} {τ : List V} (h : IsLive G a (x :: τ)) (hτ : τ ≠ []) :
    IsLive G a τ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, (List.nodup_cons.1 h2).2, h3.tail⟩
  rw [show x :: τ = [x] ++ τ from rfl, List.getLast?_append_of_ne_nil _ hτ] at h1
  exact h1

/-- A cycle through `y` has two edges at `y`; excluding the incoming edge leaves `2U + V`. -/
lemma sum_fresh_Vc {a : V} {τ : List V} (hτ : IsLive G a τ) :
    ∑ x ∈ freshNbrs G τ, Vc G d (x :: τ) ≤ 2 * cycD G d (τ.headD a) - Vc G d τ := by
  match τ, hτ with
  | [], hτ => exact absurd hτ.1 (by simp)
  | [y], hτ =>
    simp only [Vc, List.headD_cons, sub_zero]
    unfold cycD
    rw [show 2 * (1 / 2 * ∑ u ∈ univ.filter (G.Adj y), (d : ℝ)⁻¹ * greenTail G d 2 u y) =
      ∑ u ∈ univ.filter (G.Adj y), (d : ℝ)⁻¹ * greenTail G d 2 u y by ring]
    have e : ∑ x ∈ freshNbrs G [y], (d : ℝ)⁻¹ * greenTail G d 2 y x =
        ∑ x ∈ freshNbrs G [y], (d : ℝ)⁻¹ * greenTail G d 2 x y :=
      sum_congr rfl fun x _ => by rw [greenTail_symm]
    rw [e]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ =>
      mul_nonneg (by positivity) (greenTail_nonneg G d 2 u y)
    intro x hx
    simp only [freshNbrs, mem_filter, SimpleGraph.mem_neighborFinset] at hx
    simp only [mem_filter, mem_univ, true_and]
    exact hx.1
  | y :: p :: r, hτ =>
    have hyp : G.Adj y p := (List.isChain_cons_cons.1 hτ.2.2).1
    simp only [Vc, List.headD_cons]
    unfold cycD
    have hp : p ∈ univ.filter (G.Adj y) := by simp [hyp]
    rw [show 2 * (1 / 2 * ∑ u ∈ univ.filter (G.Adj y), (d : ℝ)⁻¹ * greenTail G d 2 u y) -
        (d : ℝ)⁻¹ * greenTail G d 2 p y =
      ∑ u ∈ (univ.filter (G.Adj y)).erase p, (d : ℝ)⁻¹ * greenTail G d 2 u y by
        rw [sum_erase_eq_sub hp]; ring]
    calc ∑ x ∈ freshNbrs G (y :: p :: r), (d : ℝ)⁻¹ * greenTail G d 2 y x
        = ∑ x ∈ freshNbrs G (y :: p :: r), (d : ℝ)⁻¹ * greenTail G d 2 x y :=
          sum_congr rfl fun x _ => by rw [greenTail_symm]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ =>
          mul_nonneg (by positivity) (greenTail_nonneg G d 2 u y)
        intro x hx
        simp only [freshNbrs, mem_filter, SimpleGraph.mem_neighborFinset, List.mem_cons,
          not_or] at hx
        simp only [mem_erase, mem_filter, mem_univ, true_and]
        exact ⟨hx.2.2.1, hx.1⟩

/-- `E Σ_i V_i ≤ d^{-1} E Σ_i (2 D(X_i) - V_i)`. -/
lemma SV_le (hd : 1 ≤ d) (a : V) :
    ∑ l ∈ liveSet G a, liveWt d l * Vc G d l ≤
      (d : ℝ)⁻¹ * ∑ τ ∈ liveSet G a, liveWt d τ * (2 * cycD G d (τ.headD a) - Vc G d τ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← sum_filter_of_ne (p := fun l => 2 ≤ l.length)]
  swap
  · intro l _ hne
    match l, hne with
    | [], h => simp [Vc] at h
    | [x], h => simp [Vc] at h
    | x :: p :: r, _ => simp
  calc ∑ l ∈ (liveSet G a).filter (fun l => 2 ≤ l.length), liveWt d l * Vc G d l
      ≤ ∑ q ∈ dp (liveSet G a) (freshNbrs G), liveWt d (q.2 :: q.1) * Vc G d (q.2 :: q.1) := by
        refine sum_le_of_surj (fun q => q.2 :: q.1)
          (fun l => mul_nonneg (liveWt_nonneg d l) (Vc_nonneg l)) ?_ (fun _ _ => le_rfl)
        intro l hl
        rw [mem_filter, mem_liveSet] at hl
        obtain ⟨hl, hlen⟩ := hl
        match l, hl, hlen with
        | x :: y :: r, hl, _ =>
          refine ⟨(y :: r, x), ?_, rfl⟩
          rw [mem_dp, mem_liveSet]
          refine ⟨live_tail' hl (List.cons_ne_nil _ _), ?_⟩
          simp only [freshNbrs, mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨(List.isChain_cons_cons.1 hl.2.2).1.symm, (List.nodup_cons.1 hl.2.1).1⟩
    _ = ∑ τ ∈ liveSet G a, ∑ x ∈ freshNbrs G τ, liveWt d (x :: τ) * Vc G d (x :: τ) := sum_dp _ _ _
    _ ≤ ∑ τ ∈ liveSet G a, liveWt d τ / d * ∑ x ∈ freshNbrs G τ, Vc G d (x :: τ) := by
        refine sum_le_sum fun τ hτ => ?_
        rw [mul_sum]
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (Vc_nonneg _)
        exact liveWt_cons_le hd (live_ne_nil ((mem_liveSet G).1 hτ)) x
    _ ≤ ∑ τ ∈ liveSet G a, liveWt d τ / d * (2 * cycD G d (τ.headD a) - Vc G d τ) := by
        refine sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left
          (sum_fresh_Vc ((mem_liveSet G).1 hτ)) (div_nonneg (liveWt_nonneg d τ) hd0.le)
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun τ _ => by ring

/-! ### The cycles avoiding the incoming edge -/

/-- The cycle `s` through the head of `l` avoids the incoming edge. -/
def Ucond (l s : List V) : Prop := ∀ p ∈ l.tail.head?, s.head? ≠ some p ∧ s.getLast? ≠ some p

instance (l : List V) : DecidablePred (Ucond l) := fun _ => by unfold Ucond; infer_instance

omit [Fintype V] [DecidableEq V] in
lemma Ucond_reverse {l s : List V} : Ucond l s.reverse ↔ Ucond l s := by
  unfold Ucond
  simp only [List.head?_reverse, List.getLast?_reverse]
  exact forall₂_congr fun _ _ => And.comm

/-- `U_i = D(X_i) - V_i ≤ ½ Σ_{oriented cycles avoiding the incoming edge} d^{-|C|}`. -/
lemma U_le {a : V} {l : List V} (hl : IsLive G a l) :
    cycD G d (l.headD a) - Vc G d l ≤
      (1 / 2) * ∑ s ∈ (OC G (l.headD a)).filter (Ucond l), cw d s := by
  match l, hl with
  | [], hl => exact absurd hl.1 (by simp)
  | [x], _ =>
    simp only [Vc, List.headD_cons, sub_zero, cycD_eq]
    rw [filter_true_of_mem fun s _ => by simp [Ucond]]
  | x :: p :: r, hl =>
    have hxp : G.Adj x p := (List.isChain_cons_cons.1 hl.2.2).1
    simp only [Vc, List.headD_cons, cycD_eq]
    have hsplit := sum_filter_add_sum_filter_not (OC G x) (Ucond (x :: p :: r)) (cw d)
    have hnot : ∑ s ∈ (OC G x).filter (fun s => ¬ Ucond (x :: p :: r) s), cw d s ≤
        ∑ s ∈ (OC G x).filter (fun s => s.head? = some p), cw d s +
          ∑ s ∈ (OC G x).filter (fun s => s.getLast? = some p), cw d s := by
      simp only [sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun s _ => ?_
      have h0 := cw_nonneg d s
      by_cases hU : Ucond (x :: p :: r) s
      · rw [if_neg (not_not.2 hU)]; split_ifs <;> linarith
      · rw [if_pos hU]
        simp only [Ucond, List.tail_cons, List.head?_cons, Option.mem_def, Option.some.injEq,
          forall_eq', not_and_or, not_not] at hU
        rcases hU with h | h
        · rw [if_pos h]; split_ifs <;> linarith
        · rw [if_pos h]; split_ifs <;> linarith
    have hrev : ∑ s ∈ (OC G x).filter (fun s => s.getLast? = some p), cw d s =
        ∑ s ∈ (OC G x).filter (fun s => s.head? = some p), cw d s := by
      refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ (fun s _ => by simp)
        (fun s _ => by simp) (fun s _ => by simp [cw])
      · intro s hs
        rw [mem_filter, mem_OC] at hs ⊢
        exact ⟨hs.1.reverse, by rw [List.head?_reverse]; exact hs.2⟩
      · intro s hs
        rw [mem_filter, mem_OC] at hs ⊢
        exact ⟨hs.1.reverse, by rw [List.getLast?_reverse]; exact hs.2⟩
    rw [hrev, OC_head_sum d hxp] at hnot
    linarith

/-! ### Cycles meeting the prefix only at the current vertex -/

lemma kraft_backs (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) :
    ∑ Q ∈ liveSet G a, ∑ _w ∈ backs G Q, liveWt d Q / d ≤ 1 := by
  calc ∑ Q ∈ liveSet G a, ∑ _w ∈ backs G Q, liveWt d Q / d
      ≤ ∑ Q ∈ (liveSet G a).filter (fun l => [a] <:+ l), disp G d Q := by
        rw [filter_true_of_mem fun l hl => suffix_start ((mem_liveSet G).1 hl)]
        refine sum_le_sum fun Q hQ => ?_
        rw [sum_const, nsmul_eq_mul]
        have := disp_ge_backs hd hdeg ((mem_liveSet G).1 hQ)
        exact le_trans (le_of_eq (by ring)) this
    _ ≤ liveWt d [a] := sum_disp_ext_le hd hdeg a [a] ((mem_liveSet G).1 (singleton_live a))
    _ = 1 := liveWt_singleton d a

/-- Cycles meeting the display only at the current vertex end the walk by a repeat of it. -/
lemma avoid_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) :
    ∑ l ∈ liveSet G a, liveWt d l *
      ∑ s ∈ (OC G (l.headD a)).filter (fun s => ∀ c ∈ s, c ∉ l), cw d s ≤ ((d : ℝ) + 1) / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hfac : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  calc ∑ l ∈ liveSet G a, liveWt d l *
        ∑ s ∈ (OC G (l.headD a)).filter (fun s => ∀ c ∈ s, c ∉ l), cw d s
      = ∑ p ∈ dp (liveSet G a) (fun l => (OC G (l.headD a)).filter (fun s => ∀ c ∈ s, c ∉ l)),
          liveWt d p.1 * cw d p.2 := by
        rw [sum_dp]; exact sum_congr rfl fun l _ => by rw [mul_sum]
    _ ≤ ∑ q ∈ dp (liveSet G a) (backs G), ((d : ℝ) + 1) / d * (liveWt d q.1 / d) := by
        refine sum_le_of_inj (fun p => (p.2.reverse ++ p.1, p.1.headD a))
          (fun q _ => mul_nonneg hfac (div_nonneg (liveWt_nonneg d _) hd0.le)) ?_ ?_ ?_
        · intro p hp
          rw [mem_dp, mem_filter, mem_OC, mem_liveSet] at hp
          obtain ⟨hl, ⟨h1, h2, h3, h4, h5⟩, hav⟩ := hp
          obtain ⟨l, s⟩ := p
          simp only at hl h1 h2 h3 h4 h5 hav ⊢
          have hne := live_ne_nil hl
          obtain ⟨x, r, rfl⟩ : ∃ x r, l = x :: r := by
            rcases l with _ | ⟨x, r⟩
            · exact absurd rfl hne
            · exact ⟨x, r, rfl⟩
          simp only [List.headD_cons] at h2 h4 h5 ⊢
          rw [mem_dp, mem_liveSet]
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hl.1
          · rw [List.nodup_append]
            refine ⟨List.nodup_reverse.2 (List.nodup_cons.1 h2).2, hl.2.1, ?_⟩
            intro b hb c hc
            rintro rfl
            exact hav b (List.mem_reverse.1 hb) hc
          · rw [List.isChain_append]
            refine ⟨List.isChain_reverse.2 (h3.imp fun _ _ h => h.symm), hl.2.2, ?_⟩
            intro u hu b hb
            rw [List.getLast?_reverse] at hu
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst hb
            exact (h4 u hu).symm
          · rw [mem_backs_iff]
            have hlen : 2 ≤ s.reverse.length := by simpa using h1
            obtain ⟨h, h', r0, hr0⟩ : ∃ h h' r0, s.reverse = h :: h' :: r0 := by
              match s.reverse, hlen with
              | h :: h' :: r0, _ => exact ⟨h, h', r0, rfl⟩
            refine ⟨h, h', r0 ++ x :: r, by rw [hr0]; rfl, ?_, by simp⟩
            have : s.getLast? = some h := by rw [← List.head?_reverse, hr0]; rfl
            exact h5 h this
        · intro p hp p' hp' heq
          simp only [Prod.mk.injEq] at heq
          obtain ⟨h1, h2⟩ := heq
          rw [mem_dp, mem_filter, mem_OC, mem_liveSet] at hp hp'
          have hne := live_ne_nil hp.1
          have hne' := live_ne_nil hp'.1
          obtain ⟨l, s⟩ := p
          obtain ⟨l', s'⟩ := p'
          simp only at h1 h2 hp hp' hne hne'
          obtain ⟨x, r, rfl⟩ : ∃ x r, l = x :: r := by
            rcases l with _ | ⟨x, r⟩
            · exact absurd rfl hne
            · exact ⟨x, r, rfl⟩
          obtain ⟨x', r', rfl⟩ : ∃ x r, l' = x :: r := by
            rcases l' with _ | ⟨x, r⟩
            · exact absurd rfl hne'
            · exact ⟨x, r, rfl⟩
          simp only [List.headD_cons] at h2 hp hp'
          subst h2
          have hx : x ∉ s.reverse := by
            rw [List.mem_reverse]; exact (List.nodup_cons.1 hp.2.1.2.1).1
          have hx' : x ∉ s'.reverse := by
            rw [List.mem_reverse]; exact (List.nodup_cons.1 hp'.2.1.2.1).1
          obtain ⟨e1, e2⟩ := append_cons_cancel hx hx' h1
          rw [List.reverse_inj] at e1
          rw [e1, e2]
        · intro p hp
          rw [mem_dp, mem_filter, mem_OC, mem_liveSet] at hp
          have hne := live_ne_nil hp.1
          have := liveWt_append_le hd hne p.2.reverse
          rw [List.length_reverse] at this
          dsimp only
          unfold cw
          have e : ((d : ℝ) + 1) / d * (liveWt d (p.2.reverse ++ p.1) / d) =
              ((d : ℝ) + 1) / d * liveWt d (p.2.reverse ++ p.1) * (d : ℝ)⁻¹ := by ring
          rw [pow_succ, ← mul_assoc, e]
          exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = ((d : ℝ) + 1) / d * ∑ Q ∈ liveSet G a, ∑ _w ∈ backs G Q, liveWt d Q / d := by
        rw [sum_dp, mul_sum]; exact sum_congr rfl fun Q _ => by rw [mul_sum]
    _ ≤ ((d : ℝ) + 1) / d * 1 := mul_le_mul_of_nonneg_left (kraft_backs hd hdeg a) hfac
    _ = ((d : ℝ) + 1) / d := mul_one _

/-! ### Cycles meeting the display before the current vertex -/

/-- The cycle `s` meets the display `l`. -/
def meets (l s : List V) : Prop := ∃ c ∈ s, c ∈ l

instance (l : List V) : DecidablePred (meets l) := fun _ => by unfold meets; infer_instance

/-- Position of the first meeting point of `s` with `l`. -/
def fidx (l s : List V) : ℕ := s.findIdx (fun c => decide (c ∈ l))

/-- The arc up to the first meeting point is no longer than its complement. -/
def good (l s : List V) : Prop := 2 * fidx l s + 1 ≤ s.length

instance (l : List V) : DecidablePred (good l) := fun _ => by unfold good; infer_instance

omit [Fintype V] in
lemma fidx_lt {l s : List V} (h : meets l s) : fidx l s < s.length := by
  obtain ⟨c, hc, hcl⟩ := h
  exact List.findIdx_lt_length.2 ⟨c, hc, by simpa using hcl⟩

omit [Fintype V] in
/-- One of the two orientations has its first arc no longer than its complement. -/
lemma good_or_rev {l s : List V} (h : meets l s) : good l s ∨ good l s.reverse := by
  have h1 := fidx_lt h
  have hr : meets l s.reverse := by
    obtain ⟨c, hc, hcl⟩ := h; exact ⟨c, List.mem_reverse.2 hc, hcl⟩
  have h2 := fidx_lt hr
  have h3 : decide (s.reverse[fidx l s.reverse] ∈ l) = true := List.findIdx_getElem (w := h2)
  rw [List.getElem_reverse] at h3
  have h4 : fidx l s ≤ s.length - 1 - fidx l s.reverse := by
    by_contra hlt
    rw [not_le] at hlt
    have h5 := of_decide_eq_false (List.not_of_lt_findIdx hlt)
    exact h5 (of_decide_eq_true h3)
  unfold good
  rw [List.length_reverse] at h2 ⊢
  omega

lemma meet_le_two_good (l : List V) (x : V) :
    ∑ s ∈ (OC G x).filter (fun s => Ucond l s ∧ meets l s), cw d s ≤
      2 * ∑ s ∈ (OC G x).filter (fun s => (Ucond l s ∧ meets l s) ∧ good l s), cw d s := by
  set S := (OC G x).filter (fun s => Ucond l s ∧ meets l s)
  have hmem : ∀ s ∈ S, s.reverse ∈ S := by
    intro s hs
    rw [mem_filter, mem_OC] at hs ⊢
    obtain ⟨h1, h2, ⟨c, hc, hcl⟩⟩ := hs
    exact ⟨h1.reverse, Ucond_reverse.2 h2, ⟨c, List.mem_reverse.2 hc, hcl⟩⟩
  have hrev : ∑ s ∈ S, (if good l s.reverse then cw d s else 0) =
      ∑ s ∈ S, (if good l s then cw d s else 0) :=
    Finset.sum_nbij' List.reverse List.reverse (fun s hs => hmem s hs) (fun s hs => hmem s hs)
      (fun s _ => by simp) (fun s _ => by simp) (fun s _ => by simp [cw])
  calc ∑ s ∈ S, cw d s
      ≤ ∑ s ∈ S, ((if good l s then cw d s else 0) + (if good l s.reverse then cw d s else 0)) := by
        refine sum_le_sum fun s hs => ?_
        have h0 := cw_nonneg d s
        rw [mem_filter] at hs
        rcases good_or_rev hs.2.2 with h | h
        · rw [if_pos h]; split_ifs <;> linarith
        · rw [if_pos h]; split_ifs <;> linarith
    _ = 2 * ∑ s ∈ S, (if good l s then cw d s else 0) := by
        rw [sum_add_distrib, hrev]; ring
    _ = 2 * ∑ s ∈ (OC G x).filter (fun s => (Ucond l s ∧ meets l s) ∧ good l s), cw d s := by
        rw [← sum_filter, filter_filter]

lemma mem_backs_of {h w : V} {rest : List V} (hadj : G.Adj h w) (hw : w ∈ rest)
    (hne : rest.head? ≠ some w) : w ∈ backs G (h :: rest) := by
  rcases rest with _ | ⟨h', r⟩
  · simp at hw
  · rw [mem_backs_iff]
    refine ⟨h, h', r, rfl, hadj, ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · simp at hne
    · exact hw

/-- The charging configuration: the arc `x → A → w` to the first meeting point `w` extends the
display to `A.reverse ++ l`, after which the step to `w` is a repeated arrival; the remaining arc
`w → C → x` is a simple path. -/
lemma charge_meet {a x w : V} {l A C : List V} (hl : IsLive G a l) (hx : l.head? = some x)
    (hs : IsOC G x (A ++ w :: C)) (hA : ∀ c ∈ A, c ∉ l) (hw : w ∈ l)
    (hU : Ucond l (A ++ w :: C)) :
    IsLive G a (A.reverse ++ l) ∧ w ∈ backs G (A.reverse ++ l) ∧ (w :: C ++ [x]) ∈ pl G w x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  have hxs : x ∉ A ++ w :: C := (List.nodup_cons.1 h2).1
  have hsnd : (A ++ w :: C).Nodup := (List.nodup_cons.1 h2).2
  have hwx : w ≠ x := fun h => hxs (h ▸ by simp)
  obtain ⟨rl, rfl⟩ : ∃ rl, l = x :: rl := List.head?_eq_some_iff.1 hx
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hl.1
  · rw [List.nodup_append]
    refine ⟨List.nodup_reverse.2 hsnd.of_append_left, hl.2.1, ?_⟩
    intro b hb c hc
    rintro rfl
    exact hA b (List.mem_reverse.1 hb) hc
  · rw [List.isChain_append]
    refine ⟨List.isChain_reverse.2 (h3.left_of_append.imp fun _ _ h => h.symm), hl.2.2, ?_⟩
    intro u hu b hb
    rw [List.getLast?_reverse] at hu
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    have hA0 : A ≠ [] := ne_nil_of_head hu
    exact (h4 u (by rw [List.head?_append_of_ne_nil _ hA0]; exact hu)).symm
  · rcases List.eq_nil_or_concat A with rfl | ⟨A', u, rfl⟩
    · simp only [List.reverse_nil, List.nil_append]
      have hwr : w ∈ rl := by
        rcases List.mem_cons.1 hw with h | h
        · exact absurd h hwx
        · exact h
      have hne : rl.head? ≠ some w := by
        intro h
        exact (hU w (by simpa using h)).1 (by simp)
      exact mem_backs_of (h4 w (by simp)) hwr hne
    · simp only [List.concat_eq_append, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append]
      have hchain := h3
      rw [List.concat_eq_append, List.isChain_append] at hchain
      refine mem_backs_of ?_ (List.mem_append_right _ hw) ?_
      · exact hchain.2.2 u (by simp) w (by simp)
      · intro h
        rcases hR : A'.reverse with _ | ⟨b, B⟩
        · rw [hR] at h
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h
          exact hwx h.symm
        · rw [hR] at h
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h
          subst h
          have hb : b ∈ A' := by rw [← List.mem_reverse, hR]; exact List.mem_cons_self
          exact hA b (by simp [hb]) hw
  · rw [mem_pl]
    refine ⟨rfl, List.getLast?_concat, ?_, ?_⟩
    · rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons]
      exact ⟨fun h => hxs (List.mem_append_right _ h), (hsnd.of_append_right)⟩
    · rw [List.isChain_append]
      refine ⟨h3.right_of_append, List.isChain_singleton x, ?_⟩
      intro u hu b hb
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      exact h5 u (by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hu)

/-- **Charging the meeting cycles** at a fixed display `l`: the shorter arc to the first earlier
site `w` is a first failure (a repeat of `w`) of the walk continued from `l`, and the complementary
arc is a simple path `w → X_i` of length at least the arc length. -/
lemma meet_good_le (hd : 1 ≤ d) {a : V} {l : List V} (hl : IsLive G a l) :
    liveWt d l * ∑ s ∈ (OC G (l.headD a)).filter (fun s => (Ucond l s ∧ meets l s) ∧ good l s),
        cw d s ≤
      ((d : ℝ) + 1) / d * ∑ Q ∈ (liveSet G a).filter (fun Q => l <:+ Q),
        ∑ w ∈ backs G Q, liveWt d Q / d * greenTail G d (Q.length - l.length + 1) w (l.headD a) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set x := l.headD a with hxdef
  have hx : l.head? = some x := (headD_eq_iff (live_ne_nil hl)).1 rfl
  have eR : ((d : ℝ) + 1) / d * ∑ Q ∈ (liveSet G a).filter (fun Q => l <:+ Q),
        ∑ w ∈ backs G Q, liveWt d Q / d * greenTail G d (Q.length - l.length + 1) w x =
      ∑ q ∈ dp (dp ((liveSet G a).filter (fun Q => l <:+ Q)) (backs G))
          (fun q => (pl G q.2 x).filter (fun c => q.1.length - l.length + 1 ≤ c.length - 1)),
        ((d : ℝ) + 1) / d * (liveWt d q.1.1 / d * wd d q.2) := by
    rw [sum_dp, sum_dp, mul_sum]
    refine sum_congr rfl fun Q _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [greenTail_eq_gw, gw, mul_sum, mul_sum]
  rw [eR, mul_sum]
  refine sum_le_of_inj (fun s => ((((s.take (fidx l s)).reverse ++ l), s.getD (fidx l s) a),
      s.drop (fidx l s) ++ [x]))
    (fun q _ => mul_nonneg (by positivity) (mul_nonneg (div_nonneg (liveWt_nonneg d _) hd0.le)
      (wd_nonneg d _))) ?_ ?_ ?_
  · intro s hs
    rw [mem_filter, mem_OC] at hs
    obtain ⟨hs, ⟨hU, hm⟩, hg⟩ := hs
    have hi := fidx_lt hm
    have hdec : s = s.take (fidx l s) ++ s[fidx l s] :: s.drop (fidx l s + 1) := by
      rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have hA : ∀ c ∈ s.take (fidx l s), c ∉ l := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hc
      exact of_decide_eq_false (List.not_of_lt_findIdx (lt_of_lt_of_le hj (min_le_left _ _)))
    have hw : s[fidx l s] ∈ l := of_decide_eq_true (List.findIdx_getElem (w := hi))
    rw [hdec] at hs hU
    obtain ⟨hQ, hb, hc⟩ := charge_meet hl hx hs hA hw hU
    rw [mem_dp, mem_dp, mem_filter, mem_filter, mem_liveSet]
    simp only
    rw [getD_of_lt hi]
    refine ⟨⟨⟨hQ, List.suffix_append _ _⟩, hb⟩, ?_, ?_⟩
    · rw [List.drop_eq_getElem_cons hi]; exact hc
    · simp only [List.length_append, List.length_reverse, List.length_take, List.length_drop,
        List.length_singleton, min_eq_left hi.le]
      unfold good at hg
      omega
  · intro s hs s' hs' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨h1, -⟩, h2⟩ := heq
    have e1 := List.reverse_inj.1 (List.append_cancel_right h1)
    have e2 := List.append_cancel_right h2
    rw [← List.take_append_drop (fidx l s) s, ← List.take_append_drop (fidx l s') s', e1, e2]
  · intro s hs
    rw [mem_filter, mem_OC] at hs
    obtain ⟨hs, ⟨hU, hm⟩, hg⟩ := hs
    have hi := fidx_lt hm
    have hW := liveWt_append_le hd (live_ne_nil hl) (s.take (fidx l s)).reverse
    rw [List.length_reverse, List.length_take, min_eq_left hi.le] at hW
    simp only
    unfold cw wd
    rw [List.length_append, List.length_drop, List.length_singleton,
      show s.length - fidx l s + 1 - 1 = s.length - fidx l s by omega,
      show s.length + 1 = fidx l s + 1 + (s.length - fidx l s) by omega, pow_add, pow_succ]
    have e : ((d : ℝ) + 1) / d * (liveWt d ((s.take (fidx l s)).reverse ++ l) / d *
        ((d : ℝ)⁻¹) ^ (s.length - fidx l s)) =
        (((d : ℝ) + 1) / d * liveWt d ((s.take (fidx l s)).reverse ++ l)) *
          ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (s.length - fidx l s)) := by ring
    rw [e, show liveWt d l * (((d : ℝ)⁻¹) ^ fidx l s * (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (s.length - fidx l s)) =
      (liveWt d l * ((d : ℝ)⁻¹) ^ fidx l s) * ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (s.length - fidx l s)) by ring]
    exact mul_le_mul_of_nonneg_right hW (by positivity)

/-! ### Combining the charges -/

/-- **(19)–(20) for the meeting cycles**: their expected total is at most
`(d+1)/d (17√B + 6√B (Σ_v G(a,v) H(v))^{1/2})`, and by (18) `Σ_v G(a,v)H(v) ≤ 32B² F(a)`. -/
theorem meet_total_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (a : V) :
    ∑ l ∈ liveSet G a, liveWt d l *
        ∑ s ∈ (OC G (l.headD a)).filter (fun s => (Ucond l s ∧ meets l s) ∧ good l s), cw d s ≤
      ((d : ℝ) + 1) / d * (17 * Real.sqrt B + 6 * Real.sqrt B *
        Real.sqrt (32 * B ^ 2 * ∑ y, greenFn G d a y * cycD G d y)) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hB0 : 0 ≤ B := le_trans (sum_nonneg fun y _ => sq_nonneg _) (hB a)
  have hfac : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  set Hs : List V → ℝ := fun Q => ∑ k ∈ range Q.length, Hc G d (Q.getD k a) with hHs
  have hHs0 : ∀ Q, 0 ≤ Hs Q := fun Q => sum_nonneg fun k _ => Hc_nonneg d _
  set S : List V → V → ℝ := fun Q w => ∑ l ∈ (liveSet G a).filter (fun l => l <:+ Q),
    greenTail G d (Q.length - l.length + 1) w (l.headD a) with hS
  -- Step 1: per display, then exchange the display and its prefix
  have s1 : ∑ l ∈ liveSet G a, liveWt d l *
        ∑ s ∈ (OC G (l.headD a)).filter (fun s => (Ucond l s ∧ meets l s) ∧ good l s), cw d s ≤
      ((d : ℝ) + 1) / d * ∑ Q ∈ liveSet G a, ∑ w ∈ backs G Q, liveWt d Q / d * S Q w := by
    calc _ ≤ ∑ l ∈ liveSet G a, ((d : ℝ) + 1) / d * ∑ Q ∈ (liveSet G a).filter (fun Q => l <:+ Q),
          ∑ w ∈ backs G Q, liveWt d Q / d * greenTail G d (Q.length - l.length + 1) w (l.headD a) :=
          sum_le_sum fun l hl => meet_good_le hd1 ((mem_liveSet G).1 hl)
      _ = ((d : ℝ) + 1) / d * ∑ Q ∈ liveSet G a, ∑ l ∈ (liveSet G a).filter (fun l => l <:+ Q),
          ∑ w ∈ backs G Q, liveWt d Q / d * greenTail G d (Q.length - l.length + 1) w (l.headD a) := by
          rw [← mul_sum]
          congr 1
          refine Finset.sum_comm' fun l Q => ?_
          simp only [mem_filter]
          tauto
      _ = _ := by
          congr 1
          refine sum_congr rfl fun Q _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun w _ => ?_
          rw [hS, mul_sum]
  -- Step 2: the same failed target, (20)
  have s2 : ∀ Q ∈ liveSet G a, ∀ w, S Q w ≤ 17 * Real.sqrt B + 6 * Real.sqrt B * Real.sqrt (Hs Q) := by
    intro Q hQ w
    rw [hS]
    simp only
    rw [sum_suffix_eq a ((mem_liveSet G).1 hQ) (fun k v => greenTail G d (k + 1) w v)]
    exact sum_tail_le hd hdeg hB w Q.length (fun k => Q.getD k a)
  -- Step 3: the law of the display
  have s3 : ∑ Q ∈ liveSet G a, ∑ w ∈ backs G Q, liveWt d Q / d * S Q w ≤
      ∑ Q ∈ liveSet G a, disp G d Q * (17 * Real.sqrt B + 6 * Real.sqrt B * Real.sqrt (Hs Q)) := by
    refine sum_le_sum fun Q hQ => ?_
    have hK : 0 ≤ 17 * Real.sqrt B + 6 * Real.sqrt B * Real.sqrt (Hs Q) := by positivity
    calc ∑ w ∈ backs G Q, liveWt d Q / d * S Q w
        ≤ ∑ w ∈ backs G Q, liveWt d Q / d *
            (17 * Real.sqrt B + 6 * Real.sqrt B * Real.sqrt (Hs Q)) :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (s2 Q hQ w)
            (div_nonneg (liveWt_nonneg d Q) hd0.le)
      _ = liveWt d Q * (backs G Q).card / d *
            (17 * Real.sqrt B + 6 * Real.sqrt B * Real.sqrt (Hs Q)) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (disp_ge_backs hd1 hdeg ((mem_liveSet G).1 hQ)) hK
  -- Step 4: Jensen
  have hdisp0 : ∀ Q ∈ liveSet G a, 0 ≤ disp G d Q := fun Q hQ => disp_nonneg a hd1 hdeg hQ
  have hsumdisp : ∑ Q ∈ liveSet G a, disp G d Q ≤ 1 := by
    have := sum_disp_ext_le hd1 hdeg a [a] ((mem_liveSet G).1 (singleton_live a))
    rw [filter_true_of_mem fun l hl => suffix_start ((mem_liveSet G).1 hl), liveWt_singleton] at this
    exact this
  have s4 : ∑ Q ∈ liveSet G a, disp G d Q * Real.sqrt (Hs Q) ≤
      Real.sqrt (∑ Q ∈ liveSet G a, disp G d Q * Hs Q) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (liveSet G a) (fun Q => Real.sqrt (disp G d Q))
      (fun Q => Real.sqrt (disp G d Q * Hs Q))
    have e1 : ∑ Q ∈ liveSet G a, Real.sqrt (disp G d Q) * Real.sqrt (disp G d Q * Hs Q) =
        ∑ Q ∈ liveSet G a, disp G d Q * Real.sqrt (Hs Q) :=
      sum_congr rfl fun Q hQ => by
        rw [Real.sqrt_mul (hdisp0 Q hQ), ← mul_assoc, Real.mul_self_sqrt (hdisp0 Q hQ)]
    have e2 : ∑ Q ∈ liveSet G a, Real.sqrt (disp G d Q) ^ 2 = ∑ Q ∈ liveSet G a, disp G d Q :=
      sum_congr rfl fun Q hQ => Real.sq_sqrt (hdisp0 Q hQ)
    have e3 : ∑ Q ∈ liveSet G a, Real.sqrt (disp G d Q * Hs Q) ^ 2 =
        ∑ Q ∈ liveSet G a, disp G d Q * Hs Q :=
      sum_congr rfl fun Q hQ => Real.sq_sqrt (mul_nonneg (hdisp0 Q hQ) (hHs0 Q))
    rw [e1, e2, e3] at h
    refine h.trans ?_
    have : Real.sqrt (∑ Q ∈ liveSet G a, disp G d Q) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hsumdisp
    calc _ ≤ 1 * Real.sqrt (∑ Q ∈ liveSet G a, disp G d Q * Hs Q) :=
          mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      _ = _ := one_mul _
  -- Step 5: (18)
  have s5 : ∑ Q ∈ liveSet G a, disp G d Q * Hs Q ≤
      32 * B ^ 2 * ∑ y, greenFn G d a y * cycD G d y := by
    calc ∑ Q ∈ liveSet G a, disp G d Q * Hs Q
        = ∑ Q ∈ liveSet G a, ∑ l ∈ (liveSet G a).filter (fun l => l <:+ Q),
            disp G d Q * Hc G d (l.headD a) := by
          refine sum_congr rfl fun Q hQ => ?_
          have := sum_suffix_eq a ((mem_liveSet G).1 hQ) (fun _ v => Hc G d v)
          rw [hHs]
          simp only at this ⊢
          rw [← this, mul_sum]
      _ = ∑ l ∈ liveSet G a, ∑ Q ∈ (liveSet G a).filter (fun Q => l <:+ Q),
            disp G d Q * Hc G d (l.headD a) := by
          refine Finset.sum_comm' fun Q l => ?_
          simp only [mem_filter]
          tauto
      _ = ∑ l ∈ liveSet G a, Hc G d (l.headD a) *
            ∑ Q ∈ (liveSet G a).filter (fun Q => l <:+ Q), disp G d Q := by
          refine sum_congr rfl fun l _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun Q _ => by ring
      _ ≤ ∑ l ∈ liveSet G a, Hc G d (l.headD a) * liveWt d l :=
          sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
            (sum_disp_ext_le hd1 hdeg a l ((mem_liveSet G).1 hl)) (Hc_nonneg d _)
      _ = ∑ v, visit G d a v * Hc G d v := by
          rw [← sum_live_eq_visit]
          exact sum_congr rfl fun l _ => by ring
      _ ≤ ∑ v, greenFn G d a v * Hc G d v :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (visit_le_green hd1 a v) (Hc_nonneg d v)
      _ ≤ _ := sum_green_Hc_le hd hB a
  -- combine
  have hsB : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
  calc _ ≤ _ := s1
    _ ≤ ((d : ℝ) + 1) / d * ∑ Q ∈ liveSet G a,
          disp G d Q * (17 * Real.sqrt B + 6 * Real.sqrt B * Real.sqrt (Hs Q)) :=
        mul_le_mul_of_nonneg_left s3 hfac
    _ = ((d : ℝ) + 1) / d * (17 * Real.sqrt B * ∑ Q ∈ liveSet G a, disp G d Q +
          6 * Real.sqrt B * ∑ Q ∈ liveSet G a, disp G d Q * Real.sqrt (Hs Q)) := by
        congr 1
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun Q _ => by ring
    _ ≤ ((d : ℝ) + 1) / d * (17 * Real.sqrt B * 1 + 6 * Real.sqrt B *
          Real.sqrt (32 * B ^ 2 * ∑ y, greenFn G d a y * cycD G d y)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hfac
        · exact mul_le_mul_of_nonneg_left hsumdisp (by positivity)
        · exact mul_le_mul_of_nonneg_left (s4.trans (Real.sqrt_le_sqrt s5)) (by positivity)
    _ = _ := by ring

/-- **(19) + (20) + (18)**: `F(a) ≤ 27/8 + 27/4 (17√B + 6√B √(32B² F(a)))` for
`F(a) = Σ_v G(a,v) D(v)`. -/
theorem cycle_main (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (a : V) :
    ∑ v, greenFn G d a v * cycD G d v ≤ 27 / 8 + 27 / 4 * (17 * Real.sqrt B + 6 * Real.sqrt B *
      Real.sqrt (32 * B ^ 2 * ∑ v, greenFn G d a v * cycD G d v)) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hfac : ((d : ℝ) + 1) / d ≤ 3 / 2 := by rw [div_le_iff₀ hd0]; linarith
  have hfac0 : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  set F := ∑ v, greenFn G d a v * cycD G d v with hFdef
  set M := 17 * Real.sqrt B + 6 * Real.sqrt B * Real.sqrt (32 * B ^ 2 * F) with hMdef
  have hM0 : 0 ≤ M := by positivity
  set SD := ∑ l ∈ liveSet G a, liveWt d l * cycD G d (l.headD a) with hSD
  set SV := ∑ l ∈ liveSet G a, liveWt d l * Vc G d l with hSVdef
  have hSD0 : 0 ≤ SD := sum_nonneg fun l _ => mul_nonneg (liveWt_nonneg d l) (cycD_nonneg d _)
  have hSV0 : 0 ≤ SV := sum_nonneg fun l _ => mul_nonneg (liveWt_nonneg d l) (Vc_nonneg l)
  -- F ≤ (d+1)/d · SD
  have hF : F ≤ ((d : ℝ) + 1) / d * SD := by
    rw [hSD, sum_live_eq_visit, mul_sum]
    exact sum_le_sum fun v _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (green_le_visit hd1 a v) (cycD_nonneg d v)
  -- the incoming-edge cycles
  have hV : SV ≤ (d : ℝ)⁻¹ * (2 * SD - SV) := by
    have := SV_le (G := G) hd1 a
    rw [show ∑ τ ∈ liveSet G a, liveWt d τ * (2 * cycD G d (τ.headD a) - Vc G d τ) = 2 * SD - SV by
      rw [hSD, hSVdef, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun τ _ => by ring] at this
    exact this
  have hV' : ((d : ℝ) + 1) * SV ≤ 2 * SD := by
    have := mul_le_mul_of_nonneg_left hV hd0.le
    rw [← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul] at this
    linarith
  -- the cycles avoiding the incoming edge
  have hU : SD - SV ≤ (1 / 2) * (((d : ℝ) + 1) / d) + ((d : ℝ) + 1) / d * M := by
    have hav := avoid_le (G := G) hd1 hdeg a
    have hme := meet_total_le (G := G) hd hdeg hB a
    rw [← hFdef, ← hMdef] at hme
    calc SD - SV = ∑ l ∈ liveSet G a, liveWt d l * (cycD G d (l.headD a) - Vc G d l) := by
          rw [hSD, hSVdef, ← sum_sub_distrib]; exact sum_congr rfl fun l _ => by ring
      _ ≤ ∑ l ∈ liveSet G a, liveWt d l *
            ((1 / 2) * ∑ s ∈ (OC G (l.headD a)).filter (Ucond l), cw d s) :=
          sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (U_le ((mem_liveSet G).1 hl))
            (liveWt_nonneg d l)
      _ ≤ ∑ l ∈ liveSet G a, liveWt d l * ((1 / 2) *
            (∑ s ∈ (OC G (l.headD a)).filter (fun s => ∀ c ∈ s, c ∉ l), cw d s +
              2 * ∑ s ∈ (OC G (l.headD a)).filter (fun s => (Ucond l s ∧ meets l s) ∧ good l s),
                cw d s)) := by
          refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (liveWt_nonneg d l)
          rw [← sum_filter_add_sum_filter_not ((OC G (l.headD a)).filter (Ucond l)) (meets l),
            filter_filter, filter_filter]
          have h1 : ∑ s ∈ (OC G (l.headD a)).filter (fun s => Ucond l s ∧ ¬ meets l s), cw d s ≤
              ∑ s ∈ (OC G (l.headD a)).filter (fun s => ∀ c ∈ s, c ∉ l), cw d s := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => cw_nonneg d s
            intro s hs
            rw [mem_filter] at hs ⊢
            exact ⟨hs.1, fun c hc hcl => hs.2.2 ⟨c, hc, hcl⟩⟩
          have h2 := meet_le_two_good (G := G) (d := d) l (l.headD a)
          linarith
      _ = (1 / 2) * ∑ l ∈ liveSet G a, liveWt d l *
              ∑ s ∈ (OC G (l.headD a)).filter (fun s => ∀ c ∈ s, c ∉ l), cw d s +
            ∑ l ∈ liveSet G a, liveWt d l *
              ∑ s ∈ (OC G (l.headD a)).filter (fun s => (Ucond l s ∧ meets l s) ∧ good l s),
                cw d s := by
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun l _ => by ring
      _ ≤ _ := by linarith
  -- algebra
  have h3 : SD ≤ 3 * (SD - SV) := by nlinarith
  have hU' : SD - SV ≤ 3 / 4 + 3 / 2 * M := by
    have : ((d : ℝ) + 1) / d * M ≤ 3 / 2 * M := mul_le_mul_of_nonneg_right hfac hM0
    linarith
  calc F ≤ ((d : ℝ) + 1) / d * SD := hF
    _ ≤ 3 / 2 * SD := mul_le_mul_of_nonneg_right hfac hSD0
    _ ≤ 3 / 2 * (3 * (3 / 4 + 3 / 2 * M)) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by norm_num)
        linarith
    _ = 27 / 8 + 27 / 4 * M := by ring

end Walks
end CritFPTAS
