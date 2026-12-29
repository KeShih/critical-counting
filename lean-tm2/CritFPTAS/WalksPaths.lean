import CritFPTAS.WalksLostC

/-!
# Path sums for the stopped and the unrestricted walk (green.tex §`sec:greenrows`)

Source: `paper/parts/green.tex`, proof of Lemma `lem:goodrows` (lines 90–96: "take two
independent unrestricted walks … Either walk failing in that time contributes at most
`2(4r+1)² b_{8r}(v)` … the common initial segment contributes a bounded expectation by the
geometric tail of its length") and the domination of the stopped walk by the unrestricted walk
used throughout §`sec:greenrows`. General facts, reused by `goodrows_bad` and `upperflow`:

* `sum_ext_le_of_antichain`: the Kraft bound of `sum_ext_head_le` for any family of live
  prefixes no two of which extend each other (e.g. a fixed head, or a fixed length);
* `survLen n = Σ_{live l, |l| = n} π(l)` (survival to `n-1` steps): `survLen_succ`
  (one-step decomposition through fresh neighbours), `survLen_le_one`, `failProb = 1 - survLen`;
* `sum_disp_len`: `b_N(v) = Σ_{live l, |l| ≤ N} Pr(P = l)` (law of the stopping time), whence
  `failProb_nonneg` and `failProb_mono`;
* `backs`, `disp_ge_backs`: a display `l` stops through a repeated arrival at each earlier
  neighbour `y ∈ backs l` of its head with probability `π(l)/d`;
* **path-sum split** `walkP = S_t + F_t`: `S_le_walkP` (`S_t(v,w) = Σ_{live l, |l| = t+1,
  head w} π(l) ≤ walkP t v w`, via the port-level `arrive_le_KK`) and `sum_walkP_sub_S`
  (`Σ_w (walkP t v w - S_t(v,w)) = b_t(v)`);
* `sum_sq_liveWt_le`: the diagonal bound `Σ_{live l} π(l)² ≤ 4` for `d ≥ 2`;
* `walkP_nonneg`, `walkP_le_one`.
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Kraft bounds -/

/-- **Kraft bound for antichains**: if no prefix satisfying `P` properly extends another one,
then the live prefixes extending `τ` and satisfying `P` carry total weight at most `π(τ)`. -/
theorem sum_ext_le_of_antichain {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V)
    (P : List V → Prop) [DecidablePred P]
    (hP : ∀ l l' : List V, IsLive G a l' → l <:+ l' → P l → P l' → l = l') :
    ∀ τ : List V, IsLive G a τ →
      ∑ l ∈ (liveSet G a).filter (fun l => τ <:+ l ∧ P l), liveWt d l ≤ liveWt d τ := by
  suffices H : ∀ k, ∀ τ : List V, IsLive G a τ → Fintype.card V + 1 - τ.length = k →
      ∑ l ∈ (liveSet G a).filter (fun l => τ <:+ l ∧ P l), liveWt d l ≤
        liveWt d τ from fun τ hτ => H _ τ hτ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro τ hτ hk
    by_cases hv : P τ
    · have hsub : (liveSet G a).filter (fun l => τ <:+ l ∧ P l) ⊆ {τ} := by
        intro l hl
        simp only [Finset.mem_filter, mem_liveSet] at hl
        obtain ⟨hll, hs, hh⟩ := hl
        rw [Finset.mem_singleton]
        exact (hP τ l hll hs hv hh).symm
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ => liveWt_nonneg d _).trans ?_
      rw [Finset.sum_singleton]
    · have hsub : (liveSet G a).filter (fun l => τ <:+ l ∧ P l) ⊆
          (freshNbrs G τ).biUnion
            (fun u => (liveSet G a).filter (fun l => (u :: τ) <:+ l ∧ P l)) := by
        intro l hl
        simp only [Finset.mem_filter, mem_liveSet] at hl
        obtain ⟨hll, hs, hh⟩ := hl
        have hne : l ≠ τ := by rintro rfl; exact hv hh
        obtain ⟨u, hu, hsu⟩ := exists_fresh_of_suffix hτ hll hs hne
        exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨(mem_liveSet G).2 hll, hsu, hh⟩⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ => liveWt_nonneg d _).trans ?_
      refine (sum_biUnion_le_of_nonneg _ _ _ fun _ => liveWt_nonneg d _).trans ?_
      refine le_trans (Finset.sum_le_sum fun u hu => ?_) (sum_fresh_le hd hdeg hτ)
      have hu' := live_cons_fresh hτ hu
      have hlen : (u :: τ).length ≤ Fintype.card V := hu'.2.1.length_le_card
      exact ih _ (by simp only [List.length_cons] at hlen ⊢; omega) (u :: τ) hu' rfl

/-- Kraft at a fixed length, relative to a live prefix `τ`. -/
lemma sum_ext_len_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) (n : ℕ)
    (τ : List V) (hτ : IsLive G a τ) :
    ∑ l ∈ (liveSet G a).filter (fun l => τ <:+ l ∧ l.length = n), liveWt d l ≤ liveWt d τ :=
  sum_ext_le_of_antichain hd hdeg a (fun l => l.length = n)
    (fun _ _ _ hs h1 h2 => hs.eq_of_length (h1.trans h2.symm)) τ hτ

/-- Survival mass at length `n`: `Σ_{live l, |l| = n} π(l)`. -/
noncomputable def survLen (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (a : V) (n : ℕ) : ℝ :=
  ∑ l ∈ (liveSet G a).filter (fun l => l.length = n), liveWt d l

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma liveWt_singleton (d : ℕ) (a : V) : liveWt d [a] = 1 := by simp [liveWt]

lemma failProb_eq (d r : ℕ) (v : V) : failProb G d r v = 1 - survLen G d v (r + 1) := rfl

lemma survLen_nonneg (d : ℕ) (a : V) (n : ℕ) : 0 ≤ survLen G d a n :=
  Finset.sum_nonneg fun l _ => liveWt_nonneg d l

lemma survLen_le_one {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) (n : ℕ) :
    survLen G d a n ≤ 1 := by
  have h := sum_ext_len_le hd hdeg a n [a] ((mem_liveSet G).1 (singleton_live a))
  rw [liveWt_singleton] at h
  refine le_trans (le_of_eq ?_) h
  unfold survLen
  congr 1
  ext l
  simp only [Finset.mem_filter, mem_liveSet]
  exact ⟨fun ⟨hl, hh⟩ => ⟨hl, suffix_start hl, hh⟩, fun ⟨hl, _, hh⟩ => ⟨hl, hh⟩⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma live_len_one {a : V} {l : List V} (hl : IsLive G a l) (h1 : l.length = 1) : l = [a] := by
  match l, hl, h1 with
  | [x], hl, _ => simpa using hl.1

lemma survLen_one (d : ℕ) (a : V) : survLen G d a 1 = 1 := by
  unfold survLen
  have : (liveSet G a).filter (fun l => l.length = 1) = {[a]} := by
    ext l
    simp only [Finset.mem_filter, mem_liveSet, Finset.mem_singleton]
    constructor
    · rintro ⟨hl, h1⟩; exact live_len_one hl h1
    · rintro rfl; exact ⟨(mem_liveSet G).1 (singleton_live a), rfl⟩
  rw [this, Finset.sum_singleton, liveWt_singleton]

lemma survLen_zero (d : ℕ) (a : V) : survLen G d a 0 = 0 := by
  unfold survLen
  refine Finset.sum_eq_zero fun l hl => ?_
  simp only [Finset.mem_filter, mem_liveSet] at hl
  exact absurd (List.length_eq_zero_iff.1 hl.2) (live_ne_nil hl.1)

/-- The live prefixes of length `n + 1` with tail `τ` are the fresh one-step extensions. -/
lemma filter_tail_eq {a : V} {τ : List V} (hτ : IsLive G a τ) (n : ℕ) (hn : τ.length = n) :
    ((liveSet G a).filter (fun l => l.length = n + 1)).filter (fun l => l.tail = τ) =
      (freshNbrs G τ).image (fun u => u :: τ) := by
  ext l
  simp only [Finset.mem_filter, mem_liveSet, Finset.mem_image]
  constructor
  · rintro ⟨⟨hl, hlen⟩, ht⟩
    match l, hl, hlen, ht with
    | u :: τ', hl, _, ht =>
      simp only [List.tail_cons] at ht
      subst ht
      refine ⟨u, ?_, rfl⟩
      match τ', hτ, hl with
      | [], hτ, _ => exact absurd hτ.1 (by simp)
      | v :: t, _, hl =>
        simp only [freshNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨(List.isChain_cons_cons.1 hl.2.2).1.symm, (List.nodup_cons.1 hl.2.1).1⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨live_cons_fresh hτ hu, by simp [hn]⟩, rfl⟩

/-- **One-step decomposition**: `survLen (n+1) = Σ_{|τ| = n} Σ_{u fresh} π(u :: τ)` (`n ≥ 1`). -/
lemma survLen_succ (d : ℕ) (a : V) {n : ℕ} (hn : 1 ≤ n) :
    survLen G d a (n + 1) = ∑ τ ∈ (liveSet G a).filter (fun l => l.length = n),
      ∑ u ∈ freshNbrs G τ, liveWt d (u :: τ) := by
  unfold survLen
  rw [← Finset.sum_fiberwise_of_maps_to (g := List.tail)
    (t := (liveSet G a).filter (fun l => l.length = n))]
  · refine Finset.sum_congr rfl fun τ hτ => ?_
    simp only [Finset.mem_filter, mem_liveSet] at hτ
    rw [filter_tail_eq hτ.1 n hτ.2, Finset.sum_image]
    intro u _ u' _ h
    simpa using h
  · intro l hl
    simp only [Finset.mem_filter, mem_liveSet] at hl ⊢
    obtain ⟨hl, hlen⟩ := hl
    match l, hl, hlen with
    | u :: v :: t, hl, hlen =>
      refine ⟨⟨?_, (List.nodup_cons.1 hl.2.1).2, (List.isChain_cons_cons.1 hl.2.2).2⟩, ?_⟩
      · have := hl.1; rwa [List.getLast?_cons_cons] at this
      · simp only [List.length_cons, List.tail_cons] at hlen ⊢; omega
    | [u], _, hlen => simp at hlen; omega

lemma survLen_succ_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) {n : ℕ}
    (hn : 1 ≤ n) : survLen G d a (n + 1) ≤ survLen G d a n := by
  rw [survLen_succ d a hn]
  exact Finset.sum_le_sum fun τ hτ =>
    sum_fresh_le hd hdeg ((mem_liveSet G).1 (Finset.mem_filter.1 hτ).1)

/-! ### The law of the stopping time -/

/-- `Σ_{live l, |l| ≤ N} Pr(P = l) = b_N`: the display stops within `N` steps. -/
lemma sum_disp_len (d : ℕ) (a : V) (N : ℕ) :
    ∑ l ∈ (liveSet G a).filter (fun l => l.length ≤ N), disp G d l = failProb G d N a := by
  induction N with
  | zero =>
    rw [failProb_eq, survLen_one, sub_self]
    refine Finset.sum_eq_zero fun l hl => ?_
    simp only [Finset.mem_filter, mem_liveSet, Nat.le_zero] at hl
    exact absurd (List.length_eq_zero_iff.1 hl.2) (live_ne_nil hl.1)
  | succ N ih =>
    have hsplit : ∑ l ∈ (liveSet G a).filter (fun l => l.length ≤ N + 1), disp G d l =
        ∑ l ∈ (liveSet G a).filter (fun l => l.length ≤ N), disp G d l +
          ∑ l ∈ (liveSet G a).filter (fun l => l.length = N + 1), disp G d l := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h1 : l.length ≤ N
      · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
      · by_cases h2 : l.length = N + 1
        · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
        · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
    rw [hsplit, ih, failProb_eq, failProb_eq, survLen_succ d a (by omega : 1 ≤ N + 1)]
    simp only [disp, Finset.sum_sub_distrib]
    unfold survLen
    ring

lemma failProb_nonneg {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (N : ℕ) (a : V) :
    0 ≤ failProb G d N a := by
  rw [failProb_eq]; linarith [survLen_le_one hd hdeg a (N + 1)]

/-- `b_N` is nondecreasing in `N`. -/
lemma failProb_mono {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) {N N' : ℕ}
    (h : N ≤ N') : failProb G d N a ≤ failProb G d N' a := by
  rw [← sum_disp_len, ← sum_disp_len]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l hl _ =>
    disp_nonneg a hd hdeg (Finset.mem_filter.1 hl).1
  intro l hl
  simp only [Finset.mem_filter] at hl ⊢
  exact ⟨hl.1, hl.2.trans h⟩

/-- Earlier neighbours of the head of a display other than its predecessor: a step into one of
them is a repeated arrival. -/
noncomputable def backs (G : SimpleGraph V) [DecidableRel G.Adj] : List V → Finset V
  | h :: _ :: rest => (G.neighborFinset h).filter (fun y => y ∈ rest)
  | _ => ∅

omit [Fintype V] [DecidableEq V] in
lemma liveWt_cons_cons_cons (d : ℕ) (u x y : V) (t : List V) :
    liveWt d (u :: x :: y :: t) = liveWt d (x :: y :: t) / d := by
  simp only [liveWt, List.length_cons]
  rw [if_neg (by omega), if_neg (by omega)]
  rw [show t.length + 1 + 1 + 1 - 2 = (t.length + 1 + 1 - 2) + 1 by omega, pow_succ]
  ring

/-- The display stops through each `y ∈ backs l` with probability `π(l)/d`:
`π(l)·|backs l|/d ≤ Pr(P = l)`. -/
lemma disp_ge_backs {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {a : V} {l : List V}
    (hl : IsLive G a l) : liveWt d l * (backs G l).card / d ≤ disp G d l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  match l, hl with
  | [], hl => exact absurd hl.1 (by simp)
  | [x], hl =>
    simp only [backs, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div]
    exact disp_nonneg a hd hdeg ((mem_liveSet G).2 hl)
  | h :: h' :: rest, hl =>
    have hadj : G.Adj h h' := (List.isChain_cons_cons.1 hl.2.2).1
    have hnd := hl.2.1
    have hfr : freshNbrs G (h :: h' :: rest) =
        (G.neighborFinset h).filter (fun u => u ∉ h :: h' :: rest) := rfl
    have hsub : freshNbrs G (h :: h' :: rest) ∪ backs G (h :: h' :: rest) ⊆
        (G.neighborFinset h).erase h' := by
      intro u hu
      rw [Finset.mem_union, hfr] at hu
      simp only [backs, Finset.mem_filter, SimpleGraph.mem_neighborFinset, List.mem_cons,
        not_or] at hu
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      rcases hu with ⟨hu1, -, hu2, -⟩ | ⟨hu1, hu2⟩
      · exact ⟨hu2, hu1⟩
      · refine ⟨?_, hu1⟩
        rintro rfl
        exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 hu2
    have hdisj : Disjoint (freshNbrs G (h :: h' :: rest)) (backs G (h :: h' :: rest)) := by
      rw [Finset.disjoint_left, hfr]
      intro u hu hu'
      simp only [backs, Finset.mem_filter, List.mem_cons, not_or] at hu hu'
      exact hu.2.2.2 hu'.2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj),
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have hcd : ((freshNbrs G (h :: h' :: rest)).card : ℝ) +
        (backs G (h :: h' :: rest)).card ≤ d := by
      have := hdeg h
      exact_mod_cast (by omega : (freshNbrs G (h :: h' :: rest)).card +
        (backs G (h :: h' :: rest)).card ≤ d)
    have hw : ∀ u, liveWt d (u :: h :: h' :: rest) = liveWt d (h :: h' :: rest) / d :=
      fun u => liveWt_cons_cons_cons d u h h' rest
    unfold disp
    simp only [hw, Finset.sum_const, nsmul_eq_mul]
    have h0 := liveWt_nonneg d (h :: h' :: rest)
    rw [div_le_iff₀ hd0]
    have : liveWt d (h :: h' :: rest) * ((freshNbrs G (h :: h' :: rest)).card +
        (backs G (h :: h' :: rest)).card) ≤ liveWt d (h :: h' :: rest) * d :=
      mul_le_mul_of_nonneg_left hcd h0
    have e : (liveWt d (h :: h' :: rest) - ((freshNbrs G (h :: h' :: rest)).card : ℝ) *
        (liveWt d (h :: h' :: rest) / d)) * d =
        liveWt d (h :: h' :: rest) * d - (freshNbrs G (h :: h' :: rest)).card *
          liveWt d (h :: h' :: rest) := by field_simp
    rw [e]; nlinarith

/-! ### The diagonal bound -/

omit [Fintype V] [DecidableEq V] in
lemma liveWt_le_geom {d : ℕ} (hd : 2 ≤ d) {l : List V} (hl : l ≠ []) :
    liveWt d l ≤ 2 * (1 / 2 : ℝ) ^ l.length := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  match l, hl with
  | [x], _ => simp [liveWt]
  | x :: y :: t, _ =>
    simp only [liveWt, List.length_cons]
    rw [if_neg (by omega), show t.length + 1 + 1 - 2 = t.length by omega, pow_succ, pow_succ]
    have h1 : ((d : ℝ) + 1)⁻¹ ≤ 1 / 3 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    have h2 : ((d : ℝ)⁻¹) ^ t.length ≤ (1 / 2 : ℝ) ^ t.length :=
      pow_le_pow_left₀ (by positivity) (by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith) _
    have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t.length := by positivity
    calc ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ t.length ≤ 1 / 3 * (1 / 2 : ℝ) ^ t.length :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ ≤ 2 * ((1 / 2 : ℝ) ^ t.length * (1 / 2) * (1 / 2)) := by nlinarith

lemma geom_half_le (M : ℕ) : ∑ n ∈ Finset.range M, 2 * (1 / 2 : ℝ) ^ n ≤ 4 := by
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
  have e : ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M := by ring
  rw [e]; linarith

/-- **Diagonal bound**: `Σ_{live l, |l| ≤ N} π(l)² ≤ 4` (Kraft at each length and the geometric
decay of `π` in the length). -/
lemma sum_sq_liveWt_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) (N : ℕ) :
    ∑ l ∈ (liveSet G a).filter (fun l => l.length ≤ N), liveWt d l ^ 2 ≤ 4 := by
  have hd1 : 1 ≤ d := by omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := List.length) (t := Finset.range (N + 1))
    (fun l hl => Finset.mem_range.2 (by have := (Finset.mem_filter.1 hl).2; omega))]
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (geom_half_le (N + 1))
  have hsub : ((liveSet G a).filter (fun l => l.length ≤ N)).filter (fun l => l.length = n) ⊆
      (liveSet G a).filter (fun l => l.length = n) := by
    intro l hl; simp only [Finset.mem_filter] at hl ⊢; exact ⟨hl.1.1, hl.2⟩
  calc ∑ l ∈ ((liveSet G a).filter (fun l => l.length ≤ N)).filter (fun l => l.length = n),
        liveWt d l ^ 2
      ≤ ∑ l ∈ ((liveSet G a).filter (fun l => l.length ≤ N)).filter (fun l => l.length = n),
        liveWt d l * (2 * (1 / 2 : ℝ) ^ n) := by
        refine Finset.sum_le_sum fun l hl => ?_
        simp only [Finset.mem_filter, mem_liveSet] at hl
        rw [sq, ← hl.2]
        exact mul_le_mul_of_nonneg_left (liveWt_le_geom hd (live_ne_nil hl.1.1))
          (liveWt_nonneg d l)
    _ ≤ ∑ l ∈ (liveSet G a).filter (fun l => l.length = n), liveWt d l * (2 * (1 / 2 : ℝ) ^ n) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ =>
          mul_nonneg (liveWt_nonneg d l) (by positivity)
    _ = survLen G d a n * (2 * (1 / 2 : ℝ) ^ n) := by rw [survLen, Finset.sum_mul]
    _ ≤ 1 * (2 * (1 / 2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (survLen_le_one hd1 hdeg a n) (by positivity)
    _ = 2 * (1 / 2 : ℝ) ^ n := one_mul _

/-! ### Domination of the stopped walk by the unrestricted walk: `walkP = S_t + F_t` -/

variable {d : ℕ} (σ : SlotLabel G d)

/-- The last step of `K_{t+1}`: `K_{t+1} = J C K_t`. -/
lemma KK_succ_left {t : ℕ} (ht : 1 ≤ t) : KK σ (t + 1) = σ.Jm * (Cd V d * KK σ t) := by
  unfold KK Kop
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 1 + m + 1 - 1 = m + 1 by omega, show 1 + m - 1 = m by omega, pow_succ']
  simp only [Matrix.mul_assoc]

/-- The fresh vertex start at `v`: each port of `v` with probability `1/(d+1)`. -/
noncomputable def startVec (d : ℕ) (v : V) : V × Fin (d + 1) → ℝ :=
  fun q => if q.1 = v then 1 / ((d : ℝ) + 1) else 0

omit [Fintype V] [DecidableRel G.Adj] in
lemma startVec_nonneg (v : V) (q : V × Fin (d + 1)) : 0 ≤ startVec d v q := by
  unfold startVec; split_ifs <;> positivity

lemma KK_startVec_nonneg (hd : 1 ≤ d) (t : ℕ) (v : V) (q : V × Fin (d + 1)) :
    0 ≤ (KK σ t *ᵥ startVec d v) q :=
  Finset.sum_nonneg fun p _ => mul_nonneg (KK_nonneg σ hd t q p) (startVec_nonneg v p)

/-- `walkP t v w` is the mass of `K_t` (fresh start at `v`) on the ports of `w`. -/
lemma walkP_eq_port {t : ℕ} (ht : t ≠ 0) (v w : V) :
    walkP σ t v w = ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 = w),
      (KK σ t *ᵥ startVec d v) p := by
  unfold walkP
  rw [if_neg ht, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.mulVec, dotProduct, startVec, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- **Port-level domination**: the live prefixes of length `t+1` arriving at the port `p` carry
at most the mass of the unrestricted walk at `p` after `t` steps. -/
lemma arrive_le_KK (hd : 1 ≤ d) (v : V) {t : ℕ} (ht : 1 ≤ t) (p : V × Fin (d + 1)) :
    ∑ l ∈ (liveSet G v).filter (fun l => l.length = t + 1 ∧ arrivesAt σ l p), liveWt d l ≤
      (KK σ t *ᵥ startVec d v) p := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  induction t, ht using Nat.le_induction generalizing p with
  | base =>
    rw [KK_one, σ.Jm_mulVec]
    set F := (liveSet G v).filter (fun l => l.length = 1 + 1 ∧ arrivesAt σ l p)
    have hF : ∀ l ∈ F, l = [p.1, v] ∧ G.Adj p.1 v ∧ σ.slot p.1 v = p.2 := by
      intro l hl
      simp only [F, Finset.mem_filter, mem_liveSet] at hl
      obtain ⟨hll, hlen, harr⟩ := hl
      match l, hll, hlen, harr with
      | [x, y], hll, _, harr =>
        have hy : y = v := by simpa using hll.1
        subst hy
        obtain ⟨h1, h2⟩ := harr
        subst h1
        exact ⟨rfl, (List.isChain_cons_cons.1 hll.2.2).1, h2⟩
    rcases F.eq_empty_or_nonempty with h | ⟨l₀, hl₀⟩
    · rw [h, Finset.sum_empty]; exact startVec_nonneg v _
    · obtain ⟨-, hadj, hs⟩ := hF l₀ hl₀
      have hsub : F ⊆ {[p.1, v]} := fun l hl => Finset.mem_singleton.2 (hF l hl).1
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ => liveWt_nonneg d _).trans ?_
      rw [Finset.sum_singleton]
      have hp : p = (p.1, σ.slot p.1 v) := Prod.ext rfl hs.symm
      rw [hp, σ.jmap_edge hadj]
      simp [startVec, liveWt]
  | succ t ht ih =>
    rw [KK_succ_left σ ht, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, σ.Jm_mulVec,
      Cd_mulVec_eq hd]
    set F := (liveSet G v).filter (fun l => l.length = t + 1 + 1 ∧ arrivesAt σ l p)
    by_cases hp : ∃ u, G.Adj p.1 u ∧ σ.slot p.1 u = p.2
    · obtain ⟨u, hu, hs⟩ := hp
      have hj : σ.jmap p = (u, σ.slot u p.1) := by
        rw [show p = (p.1, σ.slot p.1 u) from Prod.ext rfl hs.symm]; exact σ.jmap_edge hu
      rw [hj]
      set T := (liveSet G v).filter (fun τ => τ.length = t + 1 ∧ τ.head? = some u ∧ p.1 ∉ τ)
      have h1 : ∑ l ∈ F, liveWt d l ≤ ∑ τ ∈ T, liveWt d (p.1 :: τ) := by
        have hsub : F ⊆ T.image (fun τ => p.1 :: τ) := by
          intro l hl
          simp only [F, Finset.mem_filter, mem_liveSet] at hl
          obtain ⟨hll, hlen, harr⟩ := hl
          match l, hll, hlen, harr with
          | x :: y :: rest, hll, hlen, harr =>
            obtain ⟨h1, h2⟩ := harr
            subst h1
            have hxy : G.Adj p.1 y := (List.isChain_cons_cons.1 hll.2.2).1
            have hyu : y = u := σ.inj hxy hu (h2.trans hs.symm)
            subst hyu
            refine Finset.mem_image.2 ⟨y :: rest, ?_, rfl⟩
            simp only [T, Finset.mem_filter, mem_liveSet]
            refine ⟨⟨?_, (List.nodup_cons.1 hll.2.1).2, (List.isChain_cons_cons.1 hll.2.2).2⟩,
              by simpa using hlen, rfl, (List.nodup_cons.1 hll.2.1).1⟩
            have := hll.1; rwa [List.getLast?_cons_cons] at this
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ => liveWt_nonneg d _).trans ?_
        exact Finset.sum_image_le_of_nonneg fun _ _ => liveWt_nonneg d _
      have h2 : ∀ τ ∈ T, liveWt d (p.1 :: τ) = liveWt d τ / d := by
        intro τ hτ
        simp only [T, Finset.mem_filter] at hτ
        match τ, hτ with
        | x :: y :: rest, _ => exact liveWt_cons_cons_cons d p.1 x y rest
        | [x], hτ => simp at hτ; omega
        | [], hτ => simp at hτ
      have h3 : T ⊆ (Finset.univ.erase (σ.slot u p.1)).biUnion (fun p' =>
          (liveSet G v).filter (fun l => l.length = t + 1 ∧ arrivesAt σ l (u, p'))) := by
        intro τ hτ
        simp only [T, Finset.mem_filter, mem_liveSet] at hτ
        obtain ⟨hττ, hlen, hh, hx⟩ := hτ
        match τ, hττ, hlen, hh, hx with
        | x :: y :: rest, hττ, hlen, hh, hx =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          refine Finset.mem_biUnion.2 ⟨σ.slot x y, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩,
            Finset.mem_filter.2 ⟨(mem_liveSet G).2 hττ, hlen, rfl, rfl⟩⟩
          intro he
          have hxy : G.Adj x y := (List.isChain_cons_cons.1 hττ.2.2).1
          have := σ.inj hxy hu.symm he
          subst this
          exact hx (by simp)
        | [x], _, hlen, _, _ => simp at hlen; omega
      calc ∑ l ∈ F, liveWt d l ≤ ∑ τ ∈ T, liveWt d τ / d :=
            h1.trans (le_of_eq (Finset.sum_congr rfl h2))
        _ = (∑ τ ∈ T, liveWt d τ) / d := by rw [Finset.sum_div]
        _ ≤ (∑ p' ∈ Finset.univ.erase (σ.slot u p.1), (KK σ t *ᵥ startVec d v) (u, p')) / d := by
            refine div_le_div_of_nonneg_right ?_ hd0.le
            refine (Finset.sum_le_sum_of_subset_of_nonneg h3
              fun _ _ _ => liveWt_nonneg d _).trans ?_
            refine (sum_biUnion_le_of_nonneg _ _ _ fun _ => liveWt_nonneg d _).trans ?_
            exact Finset.sum_le_sum fun p' _ => ih (u, p')
    · have hF : F = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun l hl => hp ?_
        simp only [F, Finset.mem_filter, mem_liveSet] at hl
        obtain ⟨hll, -, harr⟩ := hl
        match l, hll, harr with
        | x :: y :: _, hll, ⟨h1, h2⟩ =>
          subst h1
          exact ⟨y, (List.isChain_cons_cons.1 hll.2.2).1, h2⟩
      rw [hF, Finset.sum_empty]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => KK_startVec_nonneg σ hd t v _) hd0.le

/-- `S_t(v,w)`: the stopped walk from `v` survives `t` steps and is at `w`. -/
noncomputable def Ssurv (G : SimpleGraph V) [DecidableRel G.Adj] (d t : ℕ) (v w : V) : ℝ :=
  ∑ l ∈ (liveSet G v).filter (fun l => l.length = t + 1 ∧ l.head? = some w), liveWt d l

lemma Ssurv_nonneg (t : ℕ) (v w : V) : 0 ≤ Ssurv G d t v w :=
  Finset.sum_nonneg fun l _ => liveWt_nonneg d l

/-- **Domination** `S_t(v,w) ≤ walkP t v w`. -/
lemma Ssurv_le_walkP (hd : 1 ≤ d) (t : ℕ) (v w : V) : Ssurv G d t v w ≤ walkP σ t v w := by
  unfold Ssurv
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · unfold walkP
    rw [if_pos rfl]
    have hsub : (liveSet G v).filter (fun l => l.length = 0 + 1 ∧ l.head? = some w) ⊆
        if v = w then {[v]} else ∅ := by
      intro l hl
      simp only [Finset.mem_filter, mem_liveSet] at hl
      have := live_len_one hl.1 hl.2.1
      subst this
      simp only [List.head?_cons, Option.some.injEq] at hl
      rw [if_pos hl.2.2, Finset.mem_singleton]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => liveWt_nonneg d _).trans ?_
    split_ifs <;> simp [liveWt]
  · rw [walkP_eq_port σ (by omega)]
    have hsub : (liveSet G v).filter (fun l => l.length = t + 1 ∧ l.head? = some w) ⊆
        (Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 = w)).biUnion (fun p =>
          (liveSet G v).filter (fun l => l.length = t + 1 ∧ arrivesAt σ l p)) := by
      intro l hl
      simp only [Finset.mem_filter, mem_liveSet] at hl
      obtain ⟨hll, hlen, hh⟩ := hl
      match l, hll, hlen, hh with
      | x :: y :: rest, hll, hlen, hh =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        exact Finset.mem_biUnion.2 ⟨(x, σ.slot x y), Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩,
          Finset.mem_filter.2 ⟨(mem_liveSet G).2 hll, hlen, rfl, rfl⟩⟩
      | [x], _, hlen, _ => simp at hlen; omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => liveWt_nonneg d _).trans ?_
    refine (sum_biUnion_le_of_nonneg _ _ _ fun _ => liveWt_nonneg d _).trans ?_
    exact Finset.sum_le_sum fun p _ => arrive_le_KK σ hd v ht p

lemma sum_Ssurv (t : ℕ) (v : V) : ∑ w, Ssurv G d t v w = survLen G d v (t + 1) := by
  unfold Ssurv survLen
  rw [← sum_head_fiber ((liveSet G v).filter (fun l => l.length = t + 1))
    (fun l hl => live_ne_nil ((mem_liveSet G).1 (Finset.mem_filter.1 hl).1))]
  simp only [Finset.filter_filter]

/-- **The failing part** `F_t = walkP_t - S_t ≥ 0` has total mass `b_t(v)`. -/
lemma sum_walkP_sub_Ssurv (hd : 1 ≤ d) (t : ℕ) (v : V) :
    ∑ w, (walkP σ t v w - Ssurv G d t v w) = failProb G d t v := by
  rw [Finset.sum_sub_distrib, walkP_sum σ hd, sum_Ssurv, failProb_eq]

lemma walkP_nonneg (hd : 1 ≤ d) (t : ℕ) (v w : V) : 0 ≤ walkP σ t v w := by
  unfold walkP
  split_ifs
  · norm_num
  · norm_num
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun p _ =>
      KK_nonneg σ hd t p q)

lemma walkP_le_one (hd : 1 ≤ d) (t : ℕ) (v w : V) : walkP σ t v w ≤ 1 := by
  rw [← walkP_sum σ hd t v]
  exact Finset.single_le_sum (fun x _ => walkP_nonneg σ hd t v x) (Finset.mem_univ w)

end Walks
end CritFPTAS
