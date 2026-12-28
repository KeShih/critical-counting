import CritFPTAS.WalksPaths

/-!
# Rows of `W_R` at good vertices (green.tex Lemma `lem:goodrows`, second part)

Source: `paper/parts/green.tex` lines 90–96 (proof of Lemma `lem:goodrows`, second assertion):
"take two independent unrestricted walks from `v` of length `4r` and count coincident pairs of
times at original vertices … Either walk failing in that time contributes at most
`2(4r+1)² b_{8r}(v)`. For two simple walks their common initial segment contributes a bounded
expectation … Any further meeting gives two arms with disjoint interiors from the divergence point
to a common vertex … Following the common prefix, the first arm and the other arm in reverse
gives a nonbacktracking trajectory whose first repeat is the divergence point by time `8r` …"

Live prefixes are stored newest first, so a common initial segment is a common *suffix* `c`.

* `MinPair p p'`: `p = z :: B ++ c`, `p' = z :: B' ++ c` with disjoint arms `B`, `B'`, not both
  empty (the two simple walks up to their first meeting `z` after the divergence point `head c`);
* `exists_minpair`: two distinct live prefixes with the same head contain such a pair;
* `minpair_lam`: `λ = B'.reverse ++ p` is a live prefix whose head is adjacent to `head c`, an
  earlier vertex of `λ` other than its predecessor (`head c ∈ backs λ`): the stopped walk fails
  there with probability `π(λ)/d`;
* `sum_mpairs_le`: `Σ_{first-meeting pairs} π(p)π(p') ≤ (T+2) b_{2T}(v)` (the pair is recovered
  from `λ`, the split `|p|` and `head c`);
* `row_bound`: `Σ_w (Σ_{t ≤ T} walkP t v w)² ≤ 4 + (T+2)² b_{2T}(v) + 2(T+1)² b_T(v)`.
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### First-meeting pairs -/

/-- `q = B ++ c` with `B` disjoint from `l'` and `c` a nonempty suffix of `l'`. -/
def SplitAgainst (l' q : List V) : Prop :=
  ∃ B c : List V, q = B ++ c ∧ c ≠ [] ∧ c <:+ l' ∧ ∀ x ∈ B, x ∉ l'

/-- A first-meeting pair: `p = z :: B ++ c`, `p' = z :: B' ++ c` with disjoint arms `B`, `B'`,
not both empty. -/
def MinPair (p p' : List V) : Prop :=
  ∃ (z : V) (B B' c : List V), p = z :: (B ++ c) ∧ p' = z :: (B' ++ c) ∧ c ≠ [] ∧
    (∀ x ∈ B, x ∉ B') ∧ (B ≠ [] ∨ B' ≠ [])

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma live_tail {a x y : V} {t : List V} (h : IsLive G a (x :: y :: t)) : IsLive G a (y :: t) :=
  ⟨by have := h.1; rwa [List.getLast?_cons_cons] at this, (List.nodup_cons.1 h.2.1).2,
    (List.isChain_cons_cons.1 h.2.2).2⟩

lemma split_or_minpair {a : V} {l' : List V} (hl' : IsLive G a l') :
    ∀ q : List V, IsLive G a q →
      SplitAgainst l' q ∨ ∃ p p', p <:+ q ∧ p' <:+ l' ∧ MinPair p p'
  | [], hq => absurd hq.1 (by simp)
  | [x], hq => by
    have hx : x = a := by simpa using hq.1
    subst hx
    exact Or.inl ⟨[], [x], rfl, by simp, suffix_start hl', by simp⟩
  | x :: y :: t, hq => by
    rcases split_or_minpair hl' (y :: t) (live_tail hq) with
      ⟨B₀, c₀, hq0, hc0, hcs, hB0⟩ | ⟨p, p', hp, hp', hm⟩
    · by_cases hx : x ∈ l'
      · by_cases hs : (x :: y :: t) <:+ l'
        · exact Or.inl ⟨[], x :: y :: t, rfl, by simp, hs, by simp⟩
        · right
          obtain ⟨E, R, hE⟩ := List.append_of_mem hx
          have hxR : (x :: R) <:+ l' := ⟨E, hE.symm⟩
          have hnd : (x :: (B₀ ++ c₀)).Nodup := by rw [← hq0]; exact hq.2.1
          have hxc : x ∉ c₀ := fun h => (List.nodup_cons.1 hnd).1 (List.mem_append_right _ h)
          have hcR : c₀ <:+ R := by
            rcases List.suffix_or_suffix_of_suffix hcs hxR with h | h
            · rcases List.suffix_cons_iff.1 h with h | h
              · exact absurd (h ▸ List.mem_cons_self) hxc
              · exact h
            · exact absurd (h.subset List.mem_cons_self) hxc
          obtain ⟨B', hB'⟩ := hcR
          refine ⟨x :: y :: t, x :: R, List.suffix_refl _, hxR, x, B₀, B', c₀, by rw [hq0],
            by rw [hB'], hc0, ?_, ?_⟩
          · intro b hb hb'
            exact hB0 b hb (hxR.subset (List.mem_cons_of_mem _ (hB' ▸ List.mem_append_left _ hb')))
          · by_contra h
            simp only [ne_eq, not_or, not_not] at h
            obtain ⟨h1, h2⟩ := h
            subst h1 h2
            apply hs
            rw [hq0]
            simpa [← hB'] using hxR
      · refine Or.inl ⟨x :: B₀, c₀, by rw [hq0]; rfl, hc0, hcs, ?_⟩
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hx
        · exact hB0 z hz
    · exact Or.inr ⟨p, p', hp.trans (List.suffix_cons _ _), hp', hm⟩

/-- Two distinct live prefixes with the same head contain a first-meeting pair. -/
lemma exists_minpair {a : V} {l l' : List V} (hl : IsLive G a l) (hl' : IsLive G a l')
    (hh : l.head? = l'.head?) (hne : l ≠ l') :
    ∃ p p', p <:+ l ∧ p' <:+ l' ∧ MinPair p p' := by
  rcases split_or_minpair hl' l hl with ⟨B, c, hlBc, hc, hcs, hB⟩ | h
  · exfalso
    obtain ⟨w, l₀, rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hl)
    have hwl' : w ∈ l' := List.mem_of_mem_head? (by rw [← hh]; rfl)
    cases B with
    | cons b B =>
      simp only [List.cons_append, List.cons.injEq] at hlBc
      exact hB b (by simp) (hlBc.1 ▸ hwl')
    | nil =>
      simp only [List.nil_append] at hlBc
      rw [← hlBc] at hcs
      obtain ⟨E, hE⟩ := hcs
      cases E with
      | nil => exact hne (by simpa using hE)
      | cons e E =>
        rw [← hE] at hh hl'
        simp only [List.head?_cons, List.cons_append, Option.some.injEq] at hh
        subst hh
        have := (List.nodup_cons.1 hl'.2.1).1
        exact this (List.mem_append_right _ (by simp))
  · exact h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma mem_tail_append_cons {y z : V} {P Y : List V} (hy : y ∈ Y) : y ∈ (P ++ z :: Y).tail := by
  cases P with
  | nil => simpa using hy
  | cons p P => simp [hy]

lemma mem_backs_cons {h y : V} {X : List V} : y ∈ backs G (h :: X) ↔ G.Adj h y ∧ y ∈ X.tail := by
  cases X with
  | nil => simp [backs]
  | cons x X => simp [backs, SimpleGraph.mem_neighborFinset]

/-- **The failing trajectory of a first-meeting pair**: `λ = B'.reverse ++ p` is live and its head
is adjacent to `y = head c`, an earlier vertex other than its predecessor. -/
lemma minpair_lam {a z y : V} {B B' c₀ : List V} (hp : IsLive G a (z :: (B ++ y :: c₀)))
    (hp' : IsLive G a (z :: (B' ++ y :: c₀))) (hdisj : ∀ x ∈ B, x ∉ B')
    (hBB : B ≠ [] ∨ B' ≠ []) :
    IsLive G a (B'.reverse ++ z :: (B ++ y :: c₀)) ∧
      y ∈ backs G (B'.reverse ++ z :: (B ++ y :: c₀)) := by
  have hnd' := hp'.2.1
  rw [List.nodup_cons, List.nodup_append] at hnd'
  obtain ⟨hzB', hB'nd, hcnd, hB'c⟩ := hnd'
  have hch' := hp'.2.2
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [List.getLast?_append]
    have := hp.1
    rw [this]; rfl
  · rw [List.nodup_append]
    refine ⟨List.nodup_reverse.2 hB'nd, hp.2.1, ?_⟩
    intro x hx w hw
    rw [List.mem_reverse] at hx
    rintro rfl
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hzB' (List.mem_append_left _ hx)
    · rcases List.mem_append.1 hw with hw | hw
      · exact hdisj x hw hx
      · exact hB'c x hx x hw rfl
  · rw [List.isChain_append]
    refine ⟨?_, hp.2.2, ?_⟩
    · rw [List.isChain_reverse]
      have : List.IsChain G.Adj B' :=
        (List.isChain_cons.1 hch').2 |>.left_of_append
      exact this.imp fun _ _ h => h.symm
    · intro x hx w hw
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
      subst hw
      rw [List.getLast?_reverse] at hx
      cases B' with
      | nil => simp at hx
      | cons b B' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have h2 : List.IsChain G.Adj (z :: b :: (B' ++ y :: c₀)) := by simpa using hch'
        exact (List.isChain_cons_cons.1 h2).1.symm
  · rcases List.eq_nil_or_concat B' with hB' | ⟨B'', b', hB'⟩
    · subst hB'
      have hB : B ≠ [] := hBB.resolve_right (by simp)
      obtain ⟨b, B₂, rfl⟩ := List.exists_cons_of_ne_nil hB
      simp only [List.reverse_nil, List.nil_append]
      rw [mem_backs_cons]
      have h2 : List.IsChain G.Adj (z :: y :: c₀) := by simpa using hch'
      exact ⟨(List.isChain_cons_cons.1 h2).1, by simp⟩
    · subst hB'
      simp only [List.concat_eq_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append]
      rw [mem_backs_cons]
      refine ⟨?_, mem_tail_append_cons (by simp)⟩
      have : List.IsChain G.Adj ((z :: B'') ++ b' :: y :: c₀) := by simpa using hch'
      exact (List.isChain_append_cons_cons.1 this).2.1

/-! ### Counting first-meeting pairs by their failing trajectories -/

/-- Recover a first-meeting pair from the trajectory `λ`, the length `n = |p|` and the repeated
vertex `y`. -/
def recon (lam : List V) (n : ℕ) (y : V) : List V × List V :=
  (lam.drop (lam.length - n),
    (lam.drop (lam.length - n)).take 1 ++ ((lam.take (lam.length - n)).reverse ++
      (lam.drop (lam.length - n)).drop ((lam.drop (lam.length - n)).idxOf y)))

omit [Fintype V] in
lemma recon_eq {z y : V} {B B' c₀ : List V} (hnd : (z :: (B ++ y :: c₀)).Nodup) :
    recon (B'.reverse ++ z :: (B ++ y :: c₀)) (z :: (B ++ y :: c₀)).length y =
      (z :: (B ++ y :: c₀), z :: (B' ++ y :: c₀)) := by
  have hlen : (B'.reverse ++ z :: (B ++ y :: c₀)).length - (z :: (B ++ y :: c₀)).length =
      B'.reverse.length := by
    simp only [List.length_append, List.length_reverse, List.length_cons]; omega
  have hnd' := hnd
  rw [List.nodup_cons, List.nodup_append] at hnd'
  have hyz : z ≠ y := fun h => hnd'.1 (by simp [h])
  have hyB : y ∉ B := fun h => hnd'.2.2.2 y h y (by simp) rfl
  have hidx : (z :: (B ++ y :: c₀)).idxOf y = B.length + 1 := by
    rw [List.idxOf_cons_ne _ hyz, List.idxOf_append, if_neg hyB, List.idxOf_cons_self]
    simp
  unfold recon
  rw [hlen, List.drop_left, List.take_left, List.reverse_reverse, hidx]
  simp

/-- First-meeting pairs of live prefixes from `v` of length at most `T + 1`. -/
noncomputable def mpairs (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (T : ℕ) :
    Finset (List V × List V) := by
  classical
  exact ((liveSet G v) ×ˢ (liveSet G v)).filter
    (fun x => MinPair x.1 x.2 ∧ x.1.length ≤ T + 1 ∧ x.2.length ≤ T + 1)

lemma mem_mpairs {v : V} {T : ℕ} {x : List V × List V} :
    x ∈ mpairs G v T ↔ (IsLive G v x.1 ∧ IsLive G v x.2) ∧ MinPair x.1 x.2 ∧
      x.1.length ≤ T + 1 ∧ x.2.length ≤ T + 1 := by
  unfold mpairs
  classical
  rw [Finset.mem_filter, Finset.mem_product, mem_liveSet, mem_liveSet]

/-- Keys `(λ, n, y)`: a live trajectory `λ` of length `≤ 2T` failing into `y ∈ backs λ`, and a
split length `n ≤ T + 1` with `y` among the last `n` vertices. -/
noncomputable def mkeys (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (T : ℕ) :
    Finset (List V × ℕ × V) :=
  (((liveSet G v).filter (fun l => l.length ≤ 2 * T)) ×ˢ
    (Finset.range (T + 2) ×ˢ (Finset.univ : Finset V))).filter
    (fun k => k.2.2 ∈ backs G k.1 ∧ k.2.2 ∈ k.1.drop (k.1.length - k.2.1))

omit [Fintype V] [DecidableEq V] in
lemma liveWt_pair_le {d : ℕ} (hd : 1 ≤ d) {p p' lam : List V} (h1 : 2 ≤ p.length)
    (h2 : 2 ≤ p'.length) (h3 : 2 ≤ lam.length) (h4 : lam.length + 2 ≤ p.length + p'.length) :
    liveWt d p * liveWt d p' ≤ liveWt d lam / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold liveWt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hx0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hx1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have hpow : ((d : ℝ)⁻¹) ^ (p.length - 2) * ((d : ℝ)⁻¹) ^ (p'.length - 2) ≤
      ((d : ℝ)⁻¹) ^ (lam.length - 2) := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hx0 hx1 (by omega)
  have hinv : ((d : ℝ) + 1)⁻¹ ≤ (d : ℝ)⁻¹ := inv_anti₀ hd0 (by linarith)
  have hA : (0 : ℝ) ≤ ((d : ℝ) + 1)⁻¹ := by positivity
  calc ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (p.length - 2) *
        (((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (p'.length - 2))
      = ((d : ℝ) + 1)⁻¹ * (((d : ℝ) + 1)⁻¹ *
          (((d : ℝ)⁻¹) ^ (p.length - 2) * ((d : ℝ)⁻¹) ^ (p'.length - 2))) := by ring
    _ ≤ ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (lam.length - 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hinv hpow (by positivity) hx0) hA
    _ = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (lam.length - 2) / d := by ring

/-- **First-meeting pairs are paid for by failures**:
`Σ_{first-meeting pairs, |p|,|p'| ≤ T+1} π(p)π(p') ≤ (T+2) b_{2T}(v)`. -/
lemma sum_mpairs_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) (T : ℕ) :
    ∑ x ∈ mpairs G v T, liveWt d x.1 * liveWt d x.2 ≤
      ((T : ℝ) + 2) * failProb G d (2 * T) v := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set ψ : List V × ℕ × V → List V × List V := fun k => recon k.1 k.2.1 k.2.2 with hψ
  set f : List V × List V → ℝ :=
    fun x => if x ∈ mpairs G v T then liveWt d x.1 * liveWt d x.2 else 0 with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    simp only [hf]; split_ifs
    · exact mul_nonneg (liveWt_nonneg d _) (liveWt_nonneg d _)
    · exact le_rfl
  have hcover : mpairs G v T ⊆ (mkeys G v T).image ψ := by
    rintro ⟨p, p'⟩ hx
    rw [mem_mpairs] at hx
    obtain ⟨⟨hl1, hl2⟩, ⟨z, B, B', c, hp, hp', hc, hdisj, hBB⟩, hlen1, hlen2⟩ := hx
    obtain ⟨y, c₀, rfl⟩ := List.exists_cons_of_ne_nil hc
    simp only at hp hp' hlen1 hlen2 hl1 hl2
    subst hp hp'
    obtain ⟨hlam, hback⟩ := minpair_lam hl1 hl2 hdisj hBB
    refine Finset.mem_image.2 ⟨(B'.reverse ++ z :: (B ++ y :: c₀),
      (z :: (B ++ y :: c₀)).length, y), ?_, ?_⟩
    · unfold mkeys
      simp only [List.length_cons, List.length_append] at hlen1 hlen2
      have hdrop : (B'.reverse ++ z :: (B ++ y :: c₀)).drop
          ((B'.reverse ++ z :: (B ++ y :: c₀)).length - (z :: (B ++ y :: c₀)).length) =
          z :: (B ++ y :: c₀) := by
        rw [show (B'.reverse ++ z :: (B ++ y :: c₀)).length - (z :: (B ++ y :: c₀)).length =
          B'.reverse.length by simp only [List.length_append, List.length_reverse,
            List.length_cons]; omega, List.drop_left]
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_filter,
        mem_liveSet, Finset.mem_range]
      refine ⟨⟨⟨hlam, ?_⟩, ?_, Finset.mem_univ _⟩, hback, ?_⟩
      · simp only [List.length_append, List.length_reverse, List.length_cons,
          List.length_append] at hlen1 hlen2 ⊢
        omega
      · simp only [List.length_cons, List.length_append]; omega
      · simp only at hdrop ⊢; rw [hdrop]; simp
    · exact recon_eq hl1.2.1
  have hpt : ∀ k ∈ mkeys G v T, f (ψ k) ≤ liveWt d k.1 / d := by
    intro k hk
    by_cases hmem : ψ k ∈ mpairs G v T
    · simp only [hf, if_pos hmem]
      have hm := (mem_mpairs.1 hmem).2.1
      obtain ⟨z, B, B', c, hp, hp', hc, -, -⟩ := hm
      have hpl : 2 ≤ (ψ k).1.length := by
        rw [hp]; obtain ⟨y, c₀, rfl⟩ := List.exists_cons_of_ne_nil hc
        simp only [List.length_cons, List.length_append]; omega
      have hpl' : 2 ≤ (ψ k).2.length := by
        rw [hp']; obtain ⟨y, c₀, rfl⟩ := List.exists_cons_of_ne_nil hc
        simp only [List.length_cons, List.length_append]; omega
      unfold mkeys at hk
      rw [Finset.mem_filter] at hk
      obtain ⟨-, hback, hy⟩ := hk
      have hlam : 2 ≤ k.1.length := by
        obtain ⟨lam, n, y⟩ := k
        match lam, hback with
        | _ :: _ :: _, _ => simp
        | [], hback => simp [backs] at hback
        | [_], hback => simp [backs] at hback
      have hidx := List.idxOf_lt_length_of_mem hy
      have hsum : k.1.length + 2 ≤ (ψ k).1.length + (ψ k).2.length := by
        simp only [hψ, recon, List.length_append, List.length_take, List.length_drop,
          List.length_reverse] at hidx ⊢
        omega
      exact liveWt_pair_le hd hpl hpl' hlam hsum
    · simp only [hf, if_neg hmem]
      exact div_nonneg (liveWt_nonneg d _) hd0.le
  have hkeys : ∑ k ∈ mkeys G v T, liveWt d k.1 / d ≤ ((T : ℝ) + 2) * failProb G d (2 * T) v := by
    have h1 : ∑ k ∈ mkeys G v T, liveWt d k.1 / d ≤
        ∑ k ∈ ((liveSet G v).filter (fun l => l.length ≤ 2 * T)) ×ˢ
          (Finset.range (T + 2) ×ˢ (Finset.univ : Finset V)),
          if k.2.2 ∈ backs G k.1 then liveWt d k.1 / d else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ => div_nonneg (liveWt_nonneg _ _) hd0.le)
      intro k hk
      unfold mkeys at hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.1⟩
    refine h1.trans ?_
    rw [Finset.sum_product, ← sum_disp_len, Finset.mul_sum]
    refine Finset.sum_le_sum fun lam hlam => ?_
    rw [Finset.sum_product]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      Finset.card_range]
    have := disp_ge_backs hd hdeg ((mem_liveSet G).1 (Finset.mem_filter.1 hlam).1)
    have h0 : (0 : ℝ) ≤ (T : ℝ) + 2 := by positivity
    push_cast
    calc ((T : ℝ) + 2) * ((backs G lam).card * (liveWt d lam / d))
        = ((T : ℝ) + 2) * (liveWt d lam * (backs G lam).card / d) := by ring
      _ ≤ ((T : ℝ) + 2) * disp G d lam := mul_le_mul_of_nonneg_left this h0
  calc ∑ x ∈ mpairs G v T, liveWt d x.1 * liveWt d x.2 = ∑ x ∈ mpairs G v T, f x :=
        Finset.sum_congr rfl fun x hx => by simp only [hf, if_pos hx]
    _ ≤ ∑ x ∈ (mkeys G v T).image ψ, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => hf0 _
    _ ≤ ∑ k ∈ mkeys G v T, f (ψ k) := Finset.sum_image_le_of_nonneg fun _ _ => hf0 _
    _ ≤ ∑ k ∈ mkeys G v T, liveWt d k.1 / d := Finset.sum_le_sum hpt
    _ ≤ _ := hkeys

/-! ### Coincidences of two surviving walks -/

/-- Live prefixes of length `≤ T+1` extending `p` weigh at most `(T+2) π(p)` (Kraft at each
length). -/
lemma sum_ext_short_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) (T : ℕ)
    {p : List V} (hp : IsLive G v p) :
    ∑ l ∈ ((liveSet G v).filter (fun l => l.length ≤ T + 1)).filter (fun l => p <:+ l),
      liveWt d l ≤ ((T : ℝ) + 2) * liveWt d p := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := List.length) (t := Finset.range (T + 2))
    (fun l hl => by simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢; omega)]
  calc _ ≤ ∑ _n ∈ Finset.range (T + 2), liveWt d p := Finset.sum_le_sum fun n _ => by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun _ _ _ => liveWt_nonneg d _) (sum_ext_len_le hd hdeg v n p hp)
          intro l hl
          simp only [Finset.mem_filter] at hl ⊢
          exact ⟨hl.1.1.1, hl.1.2, hl.2⟩
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- **Off-diagonal pairs**: distinct surviving prefixes with a common head are covered by the
extensions of first-meeting pairs. -/
lemma offdiag_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) (T : ℕ) :
    ∑ x ∈ (((liveSet G v).filter (fun l => l.length ≤ T + 1)) ×ˢ
        ((liveSet G v).filter (fun l => l.length ≤ T + 1))).filter
        (fun x => x.2.head? = x.1.head? ∧ x.2 ≠ x.1), liveWt d x.1 * liveWt d x.2 ≤
      ((T : ℝ) + 2) * ∑ x ∈ mpairs G v T, liveWt d x.1 * liveWt d x.2 := by
  set L := (liveSet G v).filter (fun l => l.length ≤ T + 1) with hL
  set E : List V × List V → Finset (List V × List V) := fun x => (L ×ˢ L).filter
    (fun y => x.1 <:+ y.1 ∧ x.2 <:+ y.2 ∧ y.2.head? = y.1.head?) with hE
  have hcov : (L ×ˢ L).filter (fun x => x.2.head? = x.1.head? ∧ x.2 ≠ x.1) ⊆
      (mpairs G v T).biUnion E := by
    rintro ⟨l, l'⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, hL, mem_liveSet] at hx
    obtain ⟨⟨⟨hl, hlen⟩, ⟨hl', hlen'⟩⟩, hh, hne⟩ := hx
    obtain ⟨p, p', hp, hp', hm⟩ := exists_minpair hl hl' hh.symm (Ne.symm hne)
    have hpne : p ≠ [] := by obtain ⟨z, B, B', c, rfl, -⟩ := hm; simp
    have hpne' : p' ≠ [] := by obtain ⟨z, B, B', c, -, rfl, -⟩ := hm; simp
    refine Finset.mem_biUnion.2 ⟨(p, p'), ?_, ?_⟩
    · rw [mem_mpairs]
      exact ⟨⟨live_of_suffix hl hp hpne, live_of_suffix hl' hp' hpne'⟩, hm,
        hp.length_le.trans hlen, hp'.length_le.trans hlen'⟩
    · simp only [hE, Finset.mem_filter, Finset.mem_product, hL, mem_liveSet]
      exact ⟨⟨⟨hl, hlen⟩, ⟨hl', hlen'⟩⟩, hp, hp', hh⟩
  have hE_le : ∀ x ∈ mpairs G v T, ∑ y ∈ E x, liveWt d y.1 * liveWt d y.2 ≤
      ((T : ℝ) + 2) * (liveWt d x.1 * liveWt d x.2) := by
    rintro ⟨p, p'⟩ hx
    rw [mem_mpairs] at hx
    obtain ⟨⟨hp, hp'⟩, -⟩ := hx
    simp only [hE]
    rw [Finset.sum_filter, Finset.sum_product]
    have hinner : ∀ l ∈ L, ∑ l' ∈ L, (if p <:+ l ∧ p' <:+ l' ∧ l'.head? = l.head? then
        liveWt d l * liveWt d l' else 0) ≤
        if p <:+ l then liveWt d l * liveWt d p' else 0 := by
      intro l hl
      simp only [hL, Finset.mem_filter, mem_liveSet] at hl
      by_cases hpl : p <:+ l
      · rw [if_pos hpl]
        simp only [hpl, true_and]
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (liveWt_nonneg d l)
        obtain ⟨w, l₀, rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hl.1)
        refine le_trans ?_ (sum_ext_head_le hd hdeg v w p' hp')
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => liveWt_nonneg d _
        intro l' hl'
        simp only [hL, Finset.mem_filter] at hl' ⊢
        exact ⟨hl'.1.1, hl'.2.1, by simpa using hl'.2.2⟩
      · rw [if_neg hpl]
        exact le_of_eq (Finset.sum_eq_zero fun l' _ => if_neg fun h => hpl h.1)
    calc ∑ l ∈ L, ∑ l' ∈ L, (if p <:+ l ∧ p' <:+ l' ∧ l'.head? = l.head? then
          liveWt d l * liveWt d l' else 0)
        ≤ ∑ l ∈ L, if p <:+ l then liveWt d l * liveWt d p' else 0 :=
          Finset.sum_le_sum hinner
      _ = (∑ l ∈ L.filter (fun l => p <:+ l), liveWt d l) * liveWt d p' := by
          rw [← Finset.sum_filter, Finset.sum_mul]
      _ ≤ (((T : ℝ) + 2) * liveWt d p) * liveWt d p' :=
          mul_le_mul_of_nonneg_right (sum_ext_short_le hd hdeg v T hp) (liveWt_nonneg d _)
      _ = _ := by ring
  calc _ ≤ ∑ y ∈ (mpairs G v T).biUnion E, liveWt d y.1 * liveWt d y.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ =>
          mul_nonneg (liveWt_nonneg d _) (liveWt_nonneg d _)
    _ ≤ ∑ x ∈ mpairs G v T, ∑ y ∈ E x, liveWt d y.1 * liveWt d y.2 :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (liveWt_nonneg d _) (liveWt_nonneg d _)
    _ ≤ ∑ x ∈ mpairs G v T, ((T : ℝ) + 2) * (liveWt d x.1 * liveWt d x.2) :=
        Finset.sum_le_sum hE_le
    _ = _ := by rw [Finset.mul_sum]

omit [Fintype V] [DecidableRel G.Adj] in
/-- Coincidence counting: `Σ_w (Σ_{l ∈ L, head w} F l)² = Σ_{l ∈ L} F(l)² + Σ_{l ≠ l', same head}
F(l)F(l')`. -/
lemma sum_sq_head_eq [Fintype V] (L : Finset (List V)) (hL : ∀ l ∈ L, l ≠ []) (F : List V → ℝ) :
    ∑ w, (∑ l ∈ L.filter (fun l => l.head? = some w), F l) ^ 2 =
      ∑ l ∈ L, F l ^ 2 + ∑ x ∈ (L ×ˢ L).filter (fun x => x.2.head? = x.1.head? ∧ x.2 ≠ x.1),
        F x.1 * F x.2 := by
  have h1 : ∀ w, (∑ l ∈ L.filter (fun l => l.head? = some w), F l) ^ 2 =
      ∑ l ∈ L.filter (fun l => l.head? = some w),
        ∑ l' ∈ L.filter (fun l' => l'.head? = l.head?), F l * F l' := by
    intro w
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2]
  simp only [h1]
  rw [sum_head_fiber L hL, Finset.sum_filter, Finset.sum_product, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only
  rw [Finset.sum_filter, sq]
  have h2 : ∀ l' ∈ L, (if l'.head? = l.head? then F l * F l' else 0) =
      (if l' = l then F l * F l' else 0) +
        (if l'.head? = l.head? ∧ l' ≠ l then F l * F l' else 0) := by
    intro l' _
    by_cases he : l' = l
    · subst he; simp
    · by_cases hh : l'.head? = l.head?
      · rw [if_pos hh, if_neg he, if_pos ⟨hh, he⟩, zero_add]
      · rw [if_neg hh, if_neg he, if_neg (fun h => hh h.1), add_zero]
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq' L l, if_pos hl]

/-- **Surviving coincidences**: `Σ_w S(w)² ≤ 4 + (T+2)² b_{2T}(v)` for the surviving part
`S(w) = Σ_{t ≤ T} S_t(v,w)`. -/
lemma sum_sq_surv_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) (T : ℕ) :
    ∑ w, (∑ l ∈ ((liveSet G v).filter (fun l => l.length ≤ T + 1)).filter
        (fun l => l.head? = some w), liveWt d l) ^ 2 ≤
      4 + ((T : ℝ) + 2) ^ 2 * failProb G d (2 * T) v := by
  have hd1 : 1 ≤ d := by omega
  rw [sum_sq_head_eq _ (fun l hl => live_ne_nil ((mem_liveSet G).1 (Finset.mem_filter.1 hl).1))]
  have h1 := sum_sq_liveWt_le hd hdeg v (T + 1)
  have h2 := offdiag_le hd1 hdeg v T
  have h3 := sum_mpairs_le hd1 hdeg v T
  have h0 : (0 : ℝ) ≤ (T : ℝ) + 2 := by positivity
  calc _ ≤ 4 + ((T : ℝ) + 2) * (((T : ℝ) + 2) * failProb G d (2 * T) v) :=
        add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left h3 h0))
    _ = _ := by ring

/-- The surviving part of `W` as a sum over live prefixes. -/
lemma sum_Ssurv_range {d : ℕ} (T : ℕ) (v w : V) :
    ∑ t ∈ Finset.range (T + 1), Ssurv G d t v w =
      ∑ l ∈ ((liveSet G v).filter (fun l => l.length ≤ T + 1)).filter
        (fun l => l.head? = some w), liveWt d l := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun l : List V => l.length - 1)
    (t := Finset.range (T + 1))
    (fun l hl => by simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢; omega)]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.1 ht
  unfold Ssurv
  congr 1
  ext l
  simp only [Finset.mem_filter, mem_liveSet]
  constructor
  · rintro ⟨hl, hlen, hh⟩
    exact ⟨⟨⟨hl, by omega⟩, hh⟩, by omega⟩
  · rintro ⟨⟨⟨hl, hlen⟩, hh⟩, ht⟩
    have := List.length_pos_iff.2 (live_ne_nil hl)
    exact ⟨hl, by omega, hh⟩

variable {d : ℕ} (σ : SlotLabel G d)

/-- **Row bound** (green.tex proof of `lem:goodrows`, second part): for the sum `W` of the
unrestricted walk over times `0, …, T` from a fresh start at `v`,
`Σ_w W(v,w)² ≤ 4 + (T+2)² b_{2T}(v) + 2(T+1)² b_T(v)`. -/
theorem row_bound (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) (T : ℕ) :
    ∑ w, (∑ t ∈ Finset.range (T + 1), walkP σ t v w) ^ 2 ≤
      4 + ((T : ℝ) + 2) ^ 2 * failProb G d (2 * T) v +
        2 * ((T : ℝ) + 1) ^ 2 * failProb G d T v := by
  have hd1 : 1 ≤ d := by omega
  set W : V → ℝ := fun w => ∑ t ∈ Finset.range (T + 1), walkP σ t v w with hW
  set S : V → ℝ := fun w => ∑ t ∈ Finset.range (T + 1), Ssurv G d t v w with hS
  have hS0 : ∀ w, 0 ≤ S w := fun w => Finset.sum_nonneg fun t _ => Ssurv_nonneg t v w
  have hSW : ∀ w, S w ≤ W w := fun w => Finset.sum_le_sum fun t _ => Ssurv_le_walkP σ hd1 t v w
  have hW1 : ∀ w, W w ≤ (T : ℝ) + 1 := by
    intro w
    calc W w ≤ ∑ _t ∈ Finset.range (T + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => walkP_le_one σ hd1 t v w
      _ = (T : ℝ) + 1 := by simp
  have hpt : ∀ w, W w ^ 2 ≤ S w ^ 2 + 2 * ((T : ℝ) + 1) * (W w - S w) := by
    intro w
    have := hS0 w; have := hSW w; have := hW1 w
    nlinarith
  have hF : ∑ w, (W w - S w) ≤ ((T : ℝ) + 1) * failProb G d T v := by
    calc ∑ w, (W w - S w) = ∑ t ∈ Finset.range (T + 1), failProb G d t v := by
          simp only [hW, hS, ← Finset.sum_sub_distrib]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => sum_walkP_sub_Ssurv σ hd1 t v
      _ ≤ ∑ _t ∈ Finset.range (T + 1), failProb G d T v :=
          Finset.sum_le_sum fun t ht =>
            failProb_mono hd1 hdeg v (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
      _ = ((T : ℝ) + 1) * failProb G d T v := by simp
  have hSsq : ∑ w, S w ^ 2 ≤ 4 + ((T : ℝ) + 2) ^ 2 * failProb G d (2 * T) v := by
    simp only [hS, sum_Ssurv_range]
    exact sum_sq_surv_le hd hdeg v T
  calc ∑ w, W w ^ 2 ≤ ∑ w, (S w ^ 2 + 2 * ((T : ℝ) + 1) * (W w - S w)) :=
        Finset.sum_le_sum fun w _ => hpt w
    _ = ∑ w, S w ^ 2 + 2 * ((T : ℝ) + 1) * ∑ w, (W w - S w) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (4 + ((T : ℝ) + 2) ^ 2 * failProb G d (2 * T) v) +
          2 * ((T : ℝ) + 1) * (((T : ℝ) + 1) * failProb G d T v) :=
        add_le_add hSsq (mul_le_mul_of_nonneg_left hF (by positivity))
    _ = _ := by ring

end Walks
end CritFPTAS
