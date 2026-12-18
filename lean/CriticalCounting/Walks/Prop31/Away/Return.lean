import CriticalCounting.Walks.Prop31.Away.Split
import CriticalCounting.Walks.Prop31.Geom.Raw

/-!
# Away/Return: the two return terms (B4.3.6)

Lane L14 (paper §9.3 "The two return terms", blueprint B4.3.6, review R-B4b). Paper (§9.3):

> Keep `χ, t, γ` fixed. We use the split sum in the proof of (eq:join) before summing over the
> length of the continuation. [...] Both bounds in (eq:twohazards) are independent of the split at
> `v`. They can thus multiply the entire sum in (eq:sharing). Now fix `ξ, j`. Its suffix determines
> `γ` and the combined weight is `d^{-|ξ|}`. Drop all remaining restrictions except simplicity.
> Summing over `j` costs at most a constant times the two sums in (eq:hazard), one in each
> direction. The remaining mass after integration over launches is at most `(G s̄)(x) ≤ P`. [...]
> Exceptional `ξ` in either direction have mass `e^{-cL⁴}` even after summing over starting points
> and lengths, up to polynomial factors in `n`.

## Results
* **`joined_le`**: for the continuation from a directed root `⟨R, a, ι⟩` (`R ⊆ S_*`) and the outer
  start `x`, `Σ_{s<N} Σ_γ µ(γ) Σ_{ω : x → y_γ} d^{-|ω|} Fret(g_γ, ω) ≤
  Σ_{t<n} Σ_{ξ ∈ spaths t x, head a} d^{-t} (hzRevSum + 2 hzSum)(ξ)`.
* **`hazard_paths_le`** (L3's (eq:hazard), both directions, I10): for `W ≥ 1`, `L ≥ 2 + log(n+2)`,
  `c₀ ≥ 0`, the right side is `≤ 3 (c₀+7) L⁴ W G(x,a) + 12 n² e^{-c₀ L⁴}`.

## Deviations
`n² e^{-c₀L⁴}` for the exceptional `ξ` (both directions, all lengths, crude bound `3n` on the hazard
sums), `d^{-t} ≤ 2 runW` for the loose start at `x`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
  CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry CriticalCounting.Walks.Prop31.Geom

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- **The joined words** `ξ = ω γ⃖` carry the return weights (B4.3.6). -/
theorem joined_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hinj : PortInj P)
    {Sst R : Finset V} (hRS : R ⊆ Sst) {a q : V} {ι : Fin (d + 1)} (ha : a ∈ R)
    (hq : P.nbr a ι = some q) (hqR : q ∉ R) (x : V) (N W : ℕ) :
    ∑ s ∈ range N, ∑ γ : Word d s, Hist.mu P ⟨R, a, ι⟩ s γ *
      ∑ ω ∈ Wd (Geom.onSet G Sst) x (endV P ⟨R, a, ι⟩ s γ),
        ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d W (eOf P a q ι s γ ++ [a]) ω
    ≤ ∑ t ∈ range (Fintype.card V), ∑ ξ ∈ (spaths (Geom.onSet G Sst) t x).filter
        (fun l => l.head? = some a),
        ((d : ℝ) ^ t)⁻¹ * (hzRevSum (Geom.onSet G Sst) d [x] W ξ +
          2 * hzSum (Geom.onSet G Sst) d [x] W ξ) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  set H := Geom.onSet G Sst
  have hdegH := Geom.onSet_degree (G := G) hdeg Sst
  set st : HState V d := ⟨R, a, ι⟩
  set XI := (range (Fintype.card V)).biUnion fun t => (spaths H t x).filter
    (fun l => l.head? = some a)
  have hXI : ∀ ξ ∈ XI, ξ ∈ SP H ∧ ∃ t, ξ ∈ spaths H t x ∧ ξ.length = t + 1 := by
    intro ξ hξ
    obtain ⟨t, -, hξ⟩ := mem_biUnion.1 hξ
    have hsp := (mem_filter.1 hξ).1
    exact ⟨mem_SP_of_mem_ext (mem_SP.2 ⟨by simp, by simp, by simp⟩) hsp, t, hsp,
      (mem_spaths.1 hsp).1⟩
  -- the right side as a sum over `XI`
  have hR : ∑ ξ ∈ XI, ((d : ℝ) ^ (ξ.length - 1))⁻¹ *
      (hzRevSum H d [x] W ξ + 2 * hzSum H d [x] W ξ) =
      ∑ t ∈ range (Fintype.card V), ∑ ξ ∈ (spaths H t x).filter (fun l => l.head? = some a),
        ((d : ℝ) ^ t)⁻¹ * (hzRevSum H d [x] W ξ + 2 * hzSum H d [x] W ξ) := by
    rw [sum_biUnion]
    · refine sum_congr rfl fun t _ => sum_congr rfl fun ξ hξ => ?_
      rw [(mem_spaths.1 (mem_filter.1 hξ).1).1, Nat.add_sub_cancel]
    · intro t _ t' _ htt
      simp only [Function.onFun]
      rw [disjoint_left]
      intro l hl hl'
      have h1 := (mem_spaths.1 (mem_filter.1 hl).1).1
      have h2 := (mem_spaths.1 (mem_filter.1 hl').1).1
      exact htt (by omega)
  rw [← hR]
  -- step 1: one continuation length at a time
  have hstep : ∀ s ∈ range N, ∑ γ : Word d s, Hist.mu P st s γ *
      ∑ ω ∈ Wd H x (endV P st s γ), ((d : ℝ) ^ (ω.length - 1))⁻¹ *
        Fret H d W (eOf P a q ι s γ ++ [a]) ω ≤
      ∑ ξ ∈ XI, ((d : ℝ) ^ (ξ.length - 1))⁻¹ *
        (if s < ξ.length then splitF H d W ξ s else 0) := by
    intro s _
    simp only [mul_sum]
    rw [sum_sigma']
    set F : (Σ _ : Word d s, List V) → ℝ := fun p => Hist.mu P st s p.1 *
      (((d : ℝ) ^ (p.2.length - 1))⁻¹ * Fret H d W (eOf P a q ι s p.1 ++ [a]) p.2)
    set Q : (Σ _ : Word d s, List V) → Prop := fun p =>
      (P.runF st s p.1).isSome ∧ (joinW (eOf P a q ι s p.1 ++ [a]) p.2).Nodup
    rw [← sum_filter_of_ne (p := Q) (fun p _ hp => by
      by_contra hQ
      apply hp
      simp only [Q, not_and_or] at hQ
      rcases hQ with h | h
      · simp [F, Hist.mu, h]
      · simp only [F, Fret]; rw [if_neg (by simpa [joinW] using h)]; ring)]
    refine sum_le_sum_of_injOn' (fun p => joinW (eOf P a q ι s p.1 ++ [a]) p.2) ?_ ?_ ?_ ?_
    · -- injectivity
      rintro ⟨γ, ω⟩ hp ⟨γ', ω'⟩ hp' he
      obtain ⟨hpσ, hQ⟩ := mem_filter.1 hp
      obtain ⟨hpσ', hQ'⟩ := mem_filter.1 hp'
      obtain ⟨s₁, h₁⟩ := Option.isSome_iff_exists.1 hQ.1
      obtain ⟨s₂, h₂⟩ := Option.isSome_iff_exists.1 hQ'.1
      obtain ⟨e, hn, hl, -, -, -, hhead, -⟩ := live_data P ha hq hqR h₁
      obtain ⟨e', hn', hl', -, -, -, hhead', -⟩ := live_data P ha hq hqR h₂
      simp only at he
      rw [eOf_eq P hn hl, eOf_eq P hn' hl'] at he
      have hω : ω ∈ Wd H x (endV P st s γ) := (mem_sigma.1 hpσ).2
      have hω' : ω' ∈ Wd H x (endV P st s γ') := (mem_sigma.1 hpσ').2
      have hlen1 : ((e ++ [a]).tail.reverse).length = s := by simp [hl]
      have hlen2 : ((e' ++ [a]).tail.reverse).length = s := by simp [hl']
      obtain ⟨htl, rfl⟩ := List.append_inj he (by rw [hlen1, hlen2])
      -- heads: both are the head of `ω`
      have hy1 : (e ++ [a]).head? = ω.head? := by
        obtain ⟨j, -, hj⟩ := mem_biUnion.1 hω
        rw [(mem_filter.1 hj).2, hhead]
        simp [endV, h₁]
      have hy2 : (e' ++ [a]).head? = ω.head? := by
        obtain ⟨j, -, hj⟩ := mem_biUnion.1 hω'
        rw [(mem_filter.1 hj).2, hhead']
        simp [endV, h₂]
      have hg : e ++ [a] = e' ++ [a] := by
        have ht := congrArg List.reverse htl
        simp only [List.reverse_reverse] at ht
        cases he1 : e ++ [a] with
        | nil => simp at he1
        | cons b r =>
          cases he2 : e' ++ [a] with
          | nil => simp at he2
          | cons b' r' =>
            rw [he1] at ht hy1
            rw [he2] at ht hy2
            simp only [List.tail_cons] at ht
            rw [← hy2] at hy1
            simp at hy1
            rw [hy1, ht]
      have hee := List.append_cancel_right hg
      have hγ := probe_inj P hinj hn hn' hee
      subst hγ
      rfl
    · -- the joined word is a simple path from `x` ending at `a`
      rintro ⟨γ, ω⟩ hp
      obtain ⟨hpσ, hQ⟩ := mem_filter.1 hp
      obtain ⟨s₁, h₁⟩ := Option.isSome_iff_exists.1 hQ.1
      obtain ⟨e, hn, hl, hnd, hch, heS, hhead, -⟩ := live_data P ha hq hqR h₁
      have hω : ω ∈ Wd H x (endV P st s γ) := (mem_sigma.1 hpσ).2
      obtain ⟨j, -, hj⟩ := mem_biUnion.1 hω
      obtain ⟨hωj, hωy⟩ := mem_filter.1 hj
      have hey : endV P st s γ = s₁.x := by simp [endV, h₁]
      have hg := probe_mem_spaths hRS ha hl hnd hch heS
      have hQ2 : (joinW (eOf P a q ι s γ ++ [a]) ω).Nodup := hQ.2
      show joinW (eOf P a q ι s γ ++ [a]) ω ∈ XI
      rw [eOf_eq P hn hl] at hQ2 ⊢
      obtain ⟨hmem, hhd, -, -, hlenξ⟩ := joinW_data hg hhead hωj (by rw [hωy, hey]) hQ2
      refine mem_biUnion.2 ⟨s + j, mem_range.2 ?_, mem_filter.2 ⟨hmem, hhd⟩⟩
      have := hQ2.length_le_card
      omega
    · -- weights
      rintro ⟨γ, ω⟩ hp
      obtain ⟨hpσ, hQ⟩ := mem_filter.1 hp
      obtain ⟨s₁, h₁⟩ := Option.isSome_iff_exists.1 hQ.1
      obtain ⟨e, hn, hl, hnd, hch, heS, hhead, -⟩ := live_data P ha hq hqR h₁
      have hω : ω ∈ Wd H x (endV P st s γ) := (mem_sigma.1 hpσ).2
      obtain ⟨j, -, hj⟩ := mem_biUnion.1 hω
      obtain ⟨hωj, hωy⟩ := mem_filter.1 hj
      have hey : endV P st s γ = s₁.x := by simp [endV, h₁]
      have hg := probe_mem_spaths hRS ha hl hnd hch heS
      have hQ2 : (joinW (eOf P a q ι s γ ++ [a]) ω).Nodup := hQ.2
      beta_reduce
      simp only [F]
      rw [eOf_eq P hn hl] at hQ2 ⊢
      obtain ⟨-, -, htake, hdrop, hlenξ⟩ :=
        joinW_data hg hhead hωj (by rw [hωy, hey]) hQ2
      have hωl := (mem_spaths.1 hωj).1
      rw [hlenξ, if_pos (by omega)]
      unfold Fret splitF
      rw [if_pos (by simpa [joinW] using hQ2), htake]
      simp only [hdrop]
      rw [hlenξ, show s + j + 1 - 1 - s = ω.length - 1 by omega, show s + j + 1 - 1 = s + j by omega,
        hωl, show j + 1 - 1 = j by omega]
      have hmu : Hist.mu P st s γ = ((d : ℝ)⁻¹) ^ s := by simp [Hist.mu, h₁]
      rw [hmu, inv_pow, pow_add, mul_inv]
      apply le_of_eq; ring
    · intro ξ hξ
      obtain ⟨hξSP, t, -, hlen⟩ := hXI ξ hξ
      refine mul_nonneg (by positivity) ?_
      split_ifs with h
      · exact splitF_nonneg hd1 hdegH hξSP W h
      · exact le_rfl
  refine (sum_le_sum hstep).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun ξ hξ => ?_
  obtain ⟨hξSP, t, hsp, hlen⟩ := hXI ξ hξ
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ s ∈ range N, (if s < ξ.length then splitF H d W ξ s else 0)
      ≤ ∑ s ∈ range (t + 1), splitF H d W ξ s := by
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun s hs _ =>
          splitF_nonneg hd1 hdegH hξSP W (by simp at hs; omega)
        intro s hs; simp at hs ⊢; omega
    _ ≤ hzRevSum H d [x] W ξ + 2 * hzSum H d [x] W ξ := splitF_sum hd hdegH hsp W

section Hazard

variable {H : SimpleGraph V} [DecidableRel H.Adj]

lemma hzRevSum_nonneg (hd : 1 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) {x : V} {t : ℕ}
    {ξ : List V} (hξ : ξ ∈ spaths H t x) (W : ℕ) : 0 ≤ hzRevSum H d [x] W ξ := by
  have hlen : ξ.length = t + 1 := (mem_spaths.1 hξ).1
  have hξSP : ξ ∈ SP H := mem_SP_of_mem_ext (mem_SP.2 ⟨by simp, by simp, by simp⟩) hξ
  have hdep : depth [x] ξ = t := by unfold depth; simp [hlen]
  have hw : word [x] ξ = ξ.reverse := by
    unfold word; rw [List.take_of_length_le (by simp [hlen])]
  unfold hzRevSum
  rw [hdep, hw]
  refine sum_nonneg fun s hs => ?_
  have hs' := mem_range.1 hs
  have e : ξ.reverse.drop (t - s) = (ξ.take (s + 1)).reverse := by
    rw [List.reverse_take, hlen]; congr 1; omega
  rw [e]
  exact hz_nonneg hd hdeg (reverse_take_mem_SP hξSP (by omega)) W

lemma hzSum_nonneg (hd : 1 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) {x : V} {t : ℕ}
    {ξ : List V} (hξ : ξ ∈ spaths H t x) (W : ℕ) : 0 ≤ hzSum H d [x] W ξ := by
  have hx : [x] ∈ SP H := mem_SP.2 ⟨by simp, by simp, by simp⟩
  unfold hzSum
  refine sum_nonneg fun i hi => hz_nonneg hd hdeg (mem_SP_of_mem_ext hx (stAt_mem_ext hξ ?_)) W
  have := mem_range.1 hi; rw [depth_of_mem_ext hξ] at this; omega

/-- **(eq:hazard) along the joined words** (L3, both directions; I10): the hazard sums of the
simple paths from `x` to `a` cost `3 (c₀+7) L⁴ W G(x,a)` off the exceptional paths, whose raw
mass is `≤ 2 e^{-c₀L⁴}` at each length. -/
theorem hazard_paths_le (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) (x a : V) {W : ℕ}
    (hW : 1 ≤ W) {L c₀ : ℝ} (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) :
    ∑ t ∈ range (Fintype.card V), ∑ ξ ∈ (spaths H t x).filter (fun l => l.head? = some a),
        ((d : ℝ) ^ t)⁻¹ * (hzRevSum H d [x] W ξ + 2 * hzSum H d [x] W ξ) ≤
      3 * ((c₀ + 7) * L ^ 4 * W) * green H d x a +
        12 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-(c₀ * L ^ 4)) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hx : [x] ∈ SP H := mem_SP.2 ⟨by simp, by simp, by simp⟩
  set n := Fintype.card V
  set A := (c₀ + 7) * L ^ 4 * W
  have hL4 : 0 ≤ L ^ 4 := by positivity
  have hWR : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hA : 0 ≤ A := by positivity
  set E := Real.exp (-(c₀ * L ^ 4))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hstep : ∀ t ∈ range n, ∑ ξ ∈ (spaths H t x).filter (fun l => l.head? = some a),
      ((d : ℝ) ^ t)⁻¹ * (hzRevSum H d [x] W ξ + 2 * hzSum H d [x] W ξ) ≤
      3 * A * greenJ H d t x a + 12 * n * E := by
    intro t _
    set BF : List V → Prop := fun ξ => (c₀ + 4) * L ^ 4 * W < hzSum H d [x] W ξ
    set BR : List V → Prop := fun ξ => A < hzRevSum H d [x] W ξ
    have hpt : ∀ ξ ∈ (spaths H t x).filter (fun l => l.head? = some a),
        ((d : ℝ) ^ t)⁻¹ * (hzRevSum H d [x] W ξ + 2 * hzSum H d [x] W ξ) ≤
        3 * A * ((d : ℝ) ^ t)⁻¹ + 6 * n * ((if BF ξ then runW d [x] ξ else 0) +
          (if BR ξ then runW d [x] ξ else 0)) := by
      intro ξ hξ
      have hsp := (mem_filter.1 hξ).1
      have hr := hzRevSum_le_card hd1 hx hsp W
      have hf := hzSum_le_card hd1 hx hsp W
      have hr0 := hzRevSum_nonneg hd1 hdeg hsp W
      have hf0 := hzSum_nonneg hd1 hdeg hsp W
      have hrw := runW_nonneg hd1 [x] ξ
      have hdd : ((d : ℝ) + 1) / d ≤ 2 := by
        rw [div_le_iff₀ hdR]; have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        linarith
      have hrun2 : ((d : ℝ) ^ t)⁻¹ ≤ 2 * runW d [x] ξ :=
        (runW_single_ge hd1 hsp).trans (by nlinarith)
      have hdt : 0 ≤ ((d : ℝ) ^ t)⁻¹ := by positivity
      have hn0 : (0 : ℝ) ≤ n := by positivity
      by_cases hb : BF ξ ∨ BR ξ
      · have h1 : (if BF ξ then runW d [x] ξ else 0) + (if BR ξ then runW d [x] ξ else 0) ≥
            runW d [x] ξ := by
          rcases hb with h | h
          · rw [if_pos h]; split_ifs <;> linarith
          · rw [if_pos h]; split_ifs <;> linarith
        have h2 : ((d : ℝ) ^ t)⁻¹ * (hzRevSum H d [x] W ξ + 2 * hzSum H d [x] W ξ) ≤
            (2 * runW d [x] ξ) * (3 * n) :=
          mul_le_mul hrun2 (by linarith) (by linarith) (by linarith)
        nlinarith
      · push Not at hb
        have h1 : hzRevSum H d [x] W ξ + 2 * hzSum H d [x] W ξ ≤ 3 * A := by
          have : (c₀ + 4) * L ^ 4 * W ≤ A := by
            simp only [A]; nlinarith
          linarith [hb.1, hb.2]
        have h2 := mul_le_mul_of_nonneg_left h1 hdt
        have h3 : 0 ≤ 6 * n * ((if BF ξ then runW d [x] ξ else 0) +
            (if BR ξ then runW d [x] ξ else 0)) := by
          have : 0 ≤ (if BF ξ then runW d [x] ξ else 0) := by split_ifs <;> linarith
          have : 0 ≤ (if BR ξ then runW d [x] ξ else 0) := by split_ifs <;> linarith
          positivity
        linarith
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have hg : ∑ ξ ∈ (spaths H t x).filter (fun l => l.head? = some a), ((d : ℝ) ^ t)⁻¹ =
        greenJ H d t x a := by rw [greenJ, sum_filter]
    rw [hg]
    have hraw : ∑ ξ ∈ (spaths H t x).filter (fun l => l.head? = some a),
        ((if BF ξ then runW d [x] ξ else 0) + (if BR ξ then runW d [x] ξ else 0)) ≤ 2 * E := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ξ _ _ => by
        have h1 := runW_nonneg hd1 [x] ξ
        split_ifs <;> linarith).trans ?_
      rw [sum_add_distrib]
      have hF : ∑ ξ ∈ spaths H t x, (if BF ξ then runW d [x] ξ else 0) ≤ E := by
        refine le_trans ?_ (hazard_raw hd1 hdeg hx hL hc₀ t)
        exact rawMass_mono hd1 [x] t fun l _ h => ⟨W, hW, h⟩
      have hR : ∑ ξ ∈ spaths H t x, (if BR ξ then runW d [x] ξ else 0) ≤ E := by
        refine le_trans ?_ (hazard_rev_raw hd1 hdeg hx hL hc₀ t)
        exact rawMass_mono hd1 [x] t fun l _ h => ⟨W, hW, h⟩
      linarith
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have : ∑ t ∈ range n, greenJ H d t x a = green H d x a := rfl
  rw [this]
  nlinarith

end Hazard

end CriticalCounting.Walks.Prop31.Away
