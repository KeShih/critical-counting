import CritFPTAS.WalksCycleA

/-!
# walks.md (20): summing the scales at the same failed target

Source: `proof/walks.md` §2.3 (lines 181–200), `paper/parts/green.tex` eqs. `eq:dyadicgreen`,
`eq:dyadiccut`, `eq:sametarget`.

For any sequence of vertices `z_0, …, z_{n-1}` (the display read backwards from the failure, so
that `T - i = k + 1`) and any vertex `w`,
`Σ_k G_{[k+1,∞)}(w, z_k) ≤ C + C (Σ_k H(z_k))^{1/2}` (`sum_tail_le`), where `H = Hc` is the
distinct-pair charge of walks.md §2 and `C` depends only on `B = max_x Σ_y G(x,y)²`.

Steps, with `r = 2^j`, `J_j = [2^{j-2}, 2^{j+1}]`:
* `tail_le_dyadic`: lengths `≤ 3` affect only `k ≤ 2`; other lengths lie in one window
  `[2^j, 2^{j+1})`, `2 ≤ j`, with `k + 1 < 2^{j+1}`;
* `dyadic_cut` (`eq:dyadiccut`): `G_{[r,2r)}(w,z) ≤ (2/r) Σ_x G_{J_r}(w,x) G_{J_r}(x,z)`, by cutting
  at the `r/2 + 1` positions in `[r/4, 3r/4]`;
* `sum_A2_le` (`eq:dyadicgreen`, first part): `Σ_r A_r(w)² ≤ 4B` (each length lies in at most four
  windows);
* `diagJ_le` (`eq:dyadicgreen`, second part): the diagonal of `A_r(v)²` is at most
  `3 · 2^{-r/4}`, by the Kraft bound at each length;
* Cauchy–Schwarz over the scales and over the at most `2r` indices of each scale.
-/

namespace CritFPTAS
namespace Walks

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- The dyadic length window `[2^j, 2^{j+1})`. -/
def inD (j L : ℕ) : Prop := 2 ^ j ≤ L ∧ L < 2 ^ (j + 1)

instance (j : ℕ) : DecidablePred (inD j) := fun _ => by unfold inD; infer_instance

omit [Fintype V] [DecidableEq V] in
lemma getD_of_lt {l : List V} {t : ℕ} (h : t < l.length) (w : V) : l.getD t w = l[t] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

lemma length_lt_card_of_mem_pl {x y : V} {c : List V} (hc : c ∈ pl G x y) :
    c.length - 1 < Fintype.card V := by
  have h1 := (mem_pl.1 hc).2.2.1.length_le_card
  have h2 : c ≠ [] := ne_nil_of_head (mem_pl.1 hc).1
  have := List.length_pos_iff.2 h2
  omega

/-- Dyadic decomposition of the Green tail. -/
lemma tail_le_dyadic (d k : ℕ) (w z : V) :
    greenTail G d (k + 1) w z ≤ (if k ≤ 2 then greenFn G d w z else 0) +
      ∑ j ∈ Ico 2 (Fintype.card V), (if k + 1 < 2 ^ (j + 1) then gw G d (inD j) w z else 0) := by
  rw [greenTail_eq_gw, gw, greenFn_eq_pl, sum_filter]
  calc ∑ c ∈ pl G w z, (if k + 1 ≤ c.length - 1 then wd d c else 0)
      ≤ ∑ c ∈ pl G w z, ((if k ≤ 2 then wd d c else 0) +
          ∑ j ∈ Ico 2 (Fintype.card V),
            (if k + 1 < 2 ^ (j + 1) ∧ inD j (c.length - 1) then wd d c else 0)) := by
        refine sum_le_sum fun c hc => ?_
        have hL := length_lt_card_of_mem_pl hc
        have h0 := wd_nonneg d c
        have hs : 0 ≤ ∑ j ∈ Ico 2 (Fintype.card V),
            (if k + 1 < 2 ^ (j + 1) ∧ inD j (c.length - 1) then wd d c else 0) :=
          sum_nonneg fun _ _ => by split_ifs <;> simp [h0]
        have hi : 0 ≤ (if k ≤ 2 then wd d c else 0) := by split_ifs <;> simp [h0]
        by_cases h1 : k + 1 ≤ c.length - 1
        · rw [if_pos h1]
          by_cases h3 : c.length - 1 ≤ 3
          · rw [if_pos (show k ≤ 2 by omega)]; linarith
          · set L := c.length - 1
            set t := Nat.log 2 L
            have hL0 : L ≠ 0 := by omega
            have ht1 : 2 ^ t ≤ L := Nat.pow_log_le_self 2 hL0
            have ht2 : L < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
            have ht3 : 2 ≤ t := by
              have : Nat.log 2 4 ≤ t := Nat.log_mono_right (by omega)
              have h4 : Nat.log 2 4 = 2 := by
                rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.log_pow (by norm_num)]
              omega
            have ht4 : t < Fintype.card V := by
              have := Nat.lt_two_pow_self (n := t)
              omega
            have hsingle : (if k + 1 < 2 ^ (t + 1) ∧ inD t L then wd d c else 0) ≤
                ∑ j ∈ Ico 2 (Fintype.card V), (if k + 1 < 2 ^ (j + 1) ∧ inD j L then wd d c else 0) :=
              single_le_sum (f := fun j => (if k + 1 < 2 ^ (j + 1) ∧ inD j L then wd d c else 0))
                (fun j _ => by split_ifs <;> simp [h0]) (mem_Ico.2 ⟨ht3, ht4⟩)
            rw [if_pos ⟨by omega, ht1, ht2⟩] at hsingle
            linarith
        · rw [if_neg h1]; linarith
    _ = (if k ≤ 2 then ∑ c ∈ pl G w z, wd d c else 0) +
          ∑ j ∈ Ico 2 (Fintype.card V),
            (if k + 1 < 2 ^ (j + 1) then
              ∑ c ∈ (pl G w z).filter (fun c => inD j (c.length - 1)), wd d c else 0) := by
        rw [sum_add_distrib, sum_comm]
        congr 1
        · split_ifs <;> simp
        · refine sum_congr rfl fun j _ => ?_
          split_ifs with h
          · rw [sum_filter]
            exact sum_congr rfl fun c _ => by simp [h]
          · simp [h]

/-- **Dyadic cut** (green.tex `eq:dyadiccut`): `G_{[r,2r)}(w,z) ≤ (2/r) Σ_x G_{J_r}(w,x)G_{J_r}(x,z)`
for `r = 2^j ≥ 4`. -/
lemma dyadic_cut (d : ℕ) {j : ℕ} (hj : 2 ≤ j) (w z : V) :
    gw G d (inD j) w z ≤ (2 / 2 ^ j) * ∑ x, gJ G d j w x * gJ G d j x z := by
  set q := 2 ^ (j - 2) with hq
  have hq4 : 2 ^ j = 4 * q := by
    rw [hq, show j = (j - 2) + 2 by omega, pow_add]; simp; ring
  have hq8 : 2 ^ (j + 1) = 8 * q := by rw [pow_succ, hq4]; ring
  have hqpos : 1 ≤ q := Nat.one_le_two_pow
  set D := (pl G w z).filter (fun c => inD j (c.length - 1))
  set T := dp (dp univ (fun x => pJ G j w x)) (fun p => pJ G j p.1 z)
  have key : ((2 * q + 1 : ℕ) : ℝ) * gw G d (inD j) w z ≤
      ∑ x, gJ G d j w x * gJ G d j x z := by
    have e1 : ((2 * q + 1 : ℕ) : ℝ) * gw G d (inD j) w z =
        ∑ p ∈ dp D (fun _ => Icc q (3 * q)), wd d p.1 := by
      rw [sum_dp, gw, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
      rw [show 3 * q + 1 - q = 2 * q + 1 by omega]
    have e2 : ∑ x, gJ G d j w x * gJ G d j x z =
        ∑ p ∈ T, wd d p.1.2 * wd d p.2 := by
      rw [sum_dp, sum_dp]
      refine sum_congr rfl fun x _ => ?_
      simp only [gJ, gw]
      rw [sum_mul_sum]
      rfl
    rw [e1, e2]
    refine sum_le_of_inj (fun p => ((p.1.getD p.2 w, p.1.take (p.2 + 1)), p.1.drop p.2))
      (fun p _ => mul_nonneg (wd_nonneg d _) (wd_nonneg d _)) ?_ ?_ ?_
    · intro p hp
      rw [mem_dp] at hp
      obtain ⟨hc, ht⟩ := hp
      rw [mem_filter, mem_pl] at hc
      obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6⟩⟩ := hc
      rw [mem_Icc] at ht
      have hlt : p.2 < p.1.length := by omega
      rw [mem_dp, mem_dp]
      refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
      · rw [pJ, mem_filter, mem_pl]
        refine ⟨⟨?_, ?_, h3.sublist (List.take_sublist _ _), h4.take _⟩, ?_⟩
        · rw [List.head?_take, if_neg (by omega)]; exact h1
        · rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel,
            List.getElem?_eq_getElem hlt, getD_of_lt hlt]
          rfl
        · show 2 ^ (j - 2) ≤ _ ∧ _ ≤ 2 ^ (j + 1)
          rw [List.length_take, min_eq_left (by omega)]; omega
      · rw [pJ, mem_filter, mem_pl]
        refine ⟨⟨?_, ?_, h3.sublist (List.drop_sublist _ _), h4.drop _⟩, ?_⟩
        · rw [List.head?_drop, List.getElem?_eq_getElem hlt, getD_of_lt hlt]
        · rw [List.getLast?_drop, if_neg (by omega)]; exact h2
        · show 2 ^ (j - 2) ≤ _ ∧ _ ≤ 2 ^ (j + 1)
          rw [List.length_drop]; omega
    · intro p hp p' hp' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨-, h1⟩, h2⟩ := h
      rw [mem_dp, mem_filter, mem_Icc] at hp hp'
      have hlt : p.2 < p.1.length := by have := hp.1.2.1; omega
      have hlt' : p'.2 < p'.1.length := by have := hp'.1.2.1; omega
      have hl := congrArg List.length h1
      rw [List.length_take, List.length_take, min_eq_left (by omega),
        min_eq_left (by omega)] at hl
      have ht : p.2 = p'.2 := by omega
      have hc : p.1 = p'.1 := by
        rw [← List.take_append_drop p.2 p.1, ← List.take_append_drop p'.2 p'.1, h2]
        congr 1
        have e : ∀ (c : List V) (t : ℕ), c.take t = (c.take (t + 1)).take t := by
          intro c t; rw [List.take_take, min_eq_left (by omega)]
        rw [e p.1 p.2, e p'.1 p'.2, h1, ht]
      exact Prod.ext hc ht
    · intro p hp
      rw [mem_dp, mem_filter, mem_Icc] at hp
      have hlt : p.2 < p.1.length := by have := hp.1.2.1; omega
      simp only [wd, List.length_take, List.length_drop, min_eq_left (show p.2 + 1 ≤ p.1.length
        by omega), Nat.add_sub_cancel, ← pow_add]
      exact le_of_eq (by congr 1; omega)
  have hS : 0 ≤ ∑ x, gJ G d j w x * gJ G d j x z :=
    sum_nonneg fun x _ => mul_nonneg (gw_nonneg _ _ _ _) (gw_nonneg _ _ _ _)
  have hg := gw_nonneg (G := G) d (inD j) w z
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hqpos
  have hq4R : (2 : ℝ) ^ j = 4 * q := by exact_mod_cast hq4
  rw [hq4R]
  push_cast at key ⊢
  rw [show (2 : ℝ) / (4 * q) = 1 / (2 * q) by field_simp; ring, one_div_mul_eq_div,
    le_div_iff₀ (by positivity)]
  nlinarith

/-- Cauchy–Schwarz for the cut (with the symmetry of `G_{J_r}`). -/
lemma cut_le_A (d j : ℕ) (w z : V) :
    ∑ x, gJ G d j w x * gJ G d j x z ≤ Real.sqrt (A2 G d j w) * Real.sqrt (A2 G d j z) := by
  have : ∑ x, gJ G d j w x * gJ G d j x z = ∑ x, gJ G d j w x * gJ G d j z x :=
    sum_congr rfl fun x _ => by simp only [gJ]; rw [gw_symm d _ x z]
  rw [this, A2, A2]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- Each length lies in at most four windows `J_j`. -/
lemma card_inJ_le (L N : ℕ) : ((Ico 2 N).filter (fun j => inJ j L)).card ≤ 4 := by
  by_cases hL : L = 0
  · subst hL
    have : (Ico 2 N).filter (fun j => inJ j 0) = ∅ := by
      refine filter_eq_empty_iff.2 fun j _ h => ?_
      have := h.1
      have : 0 < 2 ^ (j - 2) := by positivity
      omega
    rw [this]; simp
  · set t := Nat.log 2 L
    have ht1 : 2 ^ t ≤ L := Nat.pow_log_le_self 2 hL
    have ht2 : L < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
    have hsub : (Ico 2 N).filter (fun j => inJ j L) ⊆ Icc (t - 1) (t + 2) := by
      intro j hj
      rw [mem_filter] at hj
      obtain ⟨-, h1, h2⟩ := hj
      have a1 : j - 2 < t + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt h1 ht2)
      have a2 : t ≤ j + 1 := (Nat.pow_le_pow_iff_right (by norm_num)).1 (ht1.trans h2)
      rw [mem_Icc]; omega
    refine (card_le_card hsub).trans ?_
    rw [Nat.card_Icc]; omega

/-- `Σ_r A_r(w)² ≤ 4B` (green.tex `eq:dyadicgreen`). -/
lemma sum_A2_le (d : ℕ) {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (w : V) :
    ∑ j ∈ Ico 2 (Fintype.card V), A2 G d j w ≤ 4 * B := by
  have hrow : ∀ x, ∑ j ∈ Ico 2 (Fintype.card V), gJ G d j w x ≤ 4 * greenFn G d w x := by
    intro x
    simp only [gJ, gw, sum_filter]
    rw [sum_comm, greenFn_eq_pl, mul_sum]
    refine sum_le_sum fun c _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have := card_inJ_le (c.length - 1) (Fintype.card V)
    have h0 := wd_nonneg d c
    have : ((((Ico 2 (Fintype.card V)).filter (fun j => inJ j (c.length - 1))).card : ℕ) : ℝ) ≤ 4 := by
      exact_mod_cast this
    nlinarith
  calc ∑ j ∈ Ico 2 (Fintype.card V), A2 G d j w
      = ∑ x, ∑ j ∈ Ico 2 (Fintype.card V), gJ G d j w x ^ 2 := by unfold A2; rw [sum_comm]
    _ ≤ ∑ x, ∑ j ∈ Ico 2 (Fintype.card V), gJ G d j w x * greenFn G d w x := by
        refine sum_le_sum fun x _ => sum_le_sum fun j _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (gw_le_green _ _ _ _) (gw_nonneg _ _ _ _)
    _ ≤ ∑ x, 4 * greenFn G d w x ^ 2 := by
        refine sum_le_sum fun x _ => ?_
        rw [← sum_mul, sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hrow x) (greenFn_nonneg G d w x)
    _ ≤ 4 * B := by rw [← mul_sum]; linarith [hB w]

/-- Geometric tail: `Σ_{m ≤ L < M} 2^{-L} ≤ 2 · 2^{-m}`. -/
lemma geom_tail_le (m M : ℕ) :
    ∑ L ∈ range M, (if m ≤ L then (1 / 2 : ℝ) ^ L else 0) ≤ 2 * (1 / 2 : ℝ) ^ m := by
  rw [← sum_filter]
  have hsub : (range M).filter (fun L => m ≤ L) ⊆ Ico m (m + M) := by
    intro L hL; simp only [mem_filter, mem_range] at hL; rw [mem_Ico]; omega
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  rw [sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_left, pow_add, ← mul_sum]
  have h := geom_half_le M
  rw [← mul_sum] at h
  have : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  nlinarith

lemma sum_pl_symm (F : ℕ → ℝ) (x y : V) :
    ∑ c ∈ pl G x y, F c.length = ∑ c ∈ pl G y x, F c.length := by
  refine Finset.sum_nbij' List.reverse List.reverse (fun l hl => pl_reverse hl)
    (fun l hl => pl_reverse hl) (fun l _ => by simp) (fun l _ => by simp) (fun l _ => by simp)

/-- Sums over the paths ending at `v`, grouped by their start. -/
lemma sum_pl_to_live (f : List V → ℝ) (v : V) :
    ∑ x, ∑ c ∈ pl G x v, f c = ∑ c ∈ liveSet G v, f c := by
  rw [← Finset.sum_fiberwise (liveSet G v) (fun l => l.headD v) f]
  refine sum_congr rfl fun x _ => sum_congr ?_ fun _ _ => rfl
  ext l
  rw [pl, mem_filter, mem_filter]
  constructor
  · rintro ⟨hl, h⟩; exact ⟨hl, (headD_eq_iff (live_ne_nil ((mem_liveSet G).1 hl))).2 h⟩
  · rintro ⟨hl, h⟩; exact ⟨hl, (headD_eq_iff (live_ne_nil ((mem_liveSet G).1 hl))).1 h⟩

/-- Squared weights of lengths `≥ m` (as a function of the list length). -/
noncomputable def sqw (d m n : ℕ) : ℝ := if m ≤ n - 1 then (((d : ℝ)⁻¹) ^ (n - 1)) ^ 2 else 0

/-- **Diagonal bound** (green.tex `eq:dyadicgreen`, second part). -/
lemma diagJ_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {j : ℕ} (v : V) :
    diagJ G d j v ≤ 3 * (1 / 2 : ℝ) ^ (2 ^ (j - 2)) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set m := 2 ^ (j - 2) with hm_def
  have hm : 1 ≤ m := Nat.one_le_two_pow
  have step1 : diagJ G d j v ≤ ∑ x, ∑ c ∈ pl G v x, sqw d m c.length := by
    unfold diagJ
    refine sum_le_sum fun x _ => ?_
    rw [pJ, sum_filter]
    refine sum_le_sum fun c _ => ?_
    have hF0 : 0 ≤ sqw d m c.length := by unfold sqw; split_ifs <;> positivity
    by_cases h1 : inJ j (c.length - 1)
    · rw [if_pos h1]; unfold sqw; rw [if_pos h1.1]; rfl
    · rw [if_neg h1]; exact hF0
  have step2 : ∑ x, ∑ c ∈ pl G v x, sqw d m c.length = ∑ c ∈ liveSet G v, sqw d m c.length := by
    rw [← sum_pl_to_live (fun c => sqw d m c.length) v]
    exact sum_congr rfl fun x _ => sum_pl_symm (fun n => sqw d m n) v x
  have step3 : ∑ c ∈ liveSet G v, sqw d m c.length ≤ ∑ c ∈ liveSet G v,
      (3 / 2 : ℝ) * ((if m ≤ c.length - 1 then (1 / 2 : ℝ) ^ (c.length - 1) else 0) * liveWt d c) := by
    refine sum_le_sum fun c hc => ?_
    unfold sqw
    by_cases h1 : m ≤ c.length - 1
    · rw [if_pos h1, if_pos h1]
      have h2 : ¬ c.length ≤ 1 := by omega
      unfold liveWt
      rw [if_neg h2]
      set L := c.length - 1
      have hL : c.length - 2 = L - 1 := by omega
      rw [hL]
      have ha0 : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
      have ha : (d : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      have hpow : ((d : ℝ)⁻¹) ^ L ≤ (1 / 2) ^ L := pow_le_pow_left₀ ha0.le ha L
      have hinv : (d : ℝ)⁻¹ ≤ 3 / 2 * ((d : ℝ) + 1)⁻¹ := by
        have h3 : (3 / 2 : ℝ) * ((d : ℝ) + 1)⁻¹ = 3 / (2 * ((d : ℝ) + 1)) := by field_simp
        rw [h3, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hsplit : (((d : ℝ)⁻¹) ^ L) ^ 2 = ((d : ℝ)⁻¹) ^ L * (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (L - 1) := by
        rw [sq, mul_assoc, ← pow_succ', show L - 1 + 1 = L by omega]
      rw [hsplit]
      have hb : 0 ≤ ((d : ℝ)⁻¹) ^ (L - 1) := by positivity
      have hprod : ((d : ℝ)⁻¹) ^ L * (d : ℝ)⁻¹ ≤ (1 / 2) ^ L * (3 / 2 * ((d : ℝ) + 1)⁻¹) :=
        mul_le_mul hpow hinv ha0.le (by positivity)
      have := mul_le_mul_of_nonneg_right hprod hb
      linarith
    · rw [if_neg h1, if_neg h1]; simp
  have step4 : ∑ c ∈ liveSet G v,
      (3 / 2 : ℝ) * ((if m ≤ c.length - 1 then (1 / 2 : ℝ) ^ (c.length - 1) else 0) * liveWt d c) =
      (3 / 2 : ℝ) * ∑ L ∈ range (Fintype.card V),
        (if m ≤ L then (1 / 2 : ℝ) ^ L else 0) * survLen G d v (L + 1) := by
    rw [← mul_sum]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := liveSet G v) (t := range (Fintype.card V))
      (g := fun c => c.length - 1)]
    · refine sum_congr rfl fun L _ => ?_
      unfold survLen
      rw [mul_sum]
      refine sum_congr ?_ fun c hc => ?_
      · ext c
        simp only [mem_filter]
        constructor
        · rintro ⟨hc, h⟩
          have := List.length_pos_iff.2 (live_ne_nil ((mem_liveSet G).1 hc))
          exact ⟨hc, by omega⟩
        · rintro ⟨hc, h⟩; exact ⟨hc, by omega⟩
      · rw [mem_filter] at hc
        have := List.length_pos_iff.2 (live_ne_nil ((mem_liveSet G).1 hc.1))
        rw [show c.length - 1 = L by omega]
    · intro c hc
      have h1 := ((mem_liveSet G).1 hc).2.1.length_le_card
      have := List.length_pos_iff.2 (live_ne_nil ((mem_liveSet G).1 hc))
      rw [mem_range]; omega
  have step5 : ∑ L ∈ range (Fintype.card V),
      (if m ≤ L then (1 / 2 : ℝ) ^ L else 0) * survLen G d v (L + 1) ≤ 2 * (1 / 2 : ℝ) ^ m := by
    refine le_trans (sum_le_sum fun L _ => ?_) (geom_tail_le m (Fintype.card V))
    have h1 := survLen_le_one hd1 hdeg v (L + 1)
    have h2 := survLen_nonneg (G := G) (d := d) v (L + 1)
    split_ifs
    · have : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
      nlinarith
    · simp
  calc diagJ G d j v ≤ _ := step1
    _ = _ := step2
    _ ≤ _ := step3
    _ = _ := step4
    _ ≤ (3 / 2 : ℝ) * (2 * (1 / 2 : ℝ) ^ m) := by gcongr
    _ = 3 * (1 / 2 : ℝ) ^ m := by ring

lemma sum_half_pow_pred_le (N : ℕ) : ∑ j ∈ Ico 2 N, (1 / 2 : ℝ) ^ (j - 1) ≤ 1 := by
  rw [sum_Ico_eq_sum_range]
  have e : ∀ k, (1 / 2 : ℝ) ^ (2 + k - 1) = (1 / 2) * (1 / 2) ^ k := by
    intro k; rw [show 2 + k - 1 = k + 1 by omega, pow_succ]; ring
  simp only [e, ← mul_sum]
  have h := geom_half_le (N - 2)
  rw [← mul_sum] at h
  nlinarith

/-- **walks.md (20)** (green.tex `eq:sametarget`): for any vertices `z_0, …, z_{n-1}` and `w`,
`Σ_k G_{[k+1,∞)}(w, z_k) ≤ 17√B + 6√B (Σ_k H(z_k))^{1/2}`. -/
theorem sum_tail_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (w : V) (n : ℕ) (z : ℕ → V) :
    ∑ k ∈ range n, greenTail G d (k + 1) w (z k) ≤
      17 * Real.sqrt B + 6 * Real.sqrt B * Real.sqrt (∑ k ∈ range n, Hc G d (z k)) := by
  set N := Fintype.card V
  set X := ∑ k ∈ range n, Hc G d (z k) with hX
  have hX0 : 0 ≤ X := sum_nonneg fun k _ => Hc_nonneg d _
  have hB0 : 0 ≤ B := le_trans (sum_nonneg fun y _ => sq_nonneg _) (hB w)
  have hsB : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
  -- Step 1: dyadic decomposition
  have s1 : ∑ k ∈ range n, greenTail G d (k + 1) w (z k) ≤
      ∑ k ∈ range n, (if k ≤ 2 then greenFn G d w (z k) else 0) +
        ∑ k ∈ range n, ∑ j ∈ Ico 2 N,
          (if k + 1 < 2 ^ (j + 1) then gw G d (inD j) w (z k) else 0) := by
    rw [← sum_add_distrib]; exact sum_le_sum fun k _ => tail_le_dyadic d k w (z k)
  -- Step 2: lengths below four
  have s2 : ∑ k ∈ range n, (if k ≤ 2 then greenFn G d w (z k) else 0) ≤ 3 * Real.sqrt B := by
    calc ∑ k ∈ range n, (if k ≤ 2 then greenFn G d w (z k) else 0)
        ≤ ∑ k ∈ range n, (if k ≤ 2 then Real.sqrt B else 0) :=
          sum_le_sum fun k _ => by
            split_ifs
            · exact green_le_sqrt hB _ _
            · exact le_rfl
      _ = ((range n).filter (fun k => k ≤ 2)).card * Real.sqrt B := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ 3 * Real.sqrt B := by
          have hc : ((range n).filter (fun k => k ≤ 2)).card ≤ 3 := by
            have : (range n).filter (fun k => k ≤ 2) ⊆ range 3 := by
              intro k hk; rw [mem_filter] at hk; rw [mem_range]; omega
            simpa using card_le_card this
          have : (((range n).filter (fun k => k ≤ 2)).card : ℝ) ≤ 3 := by exact_mod_cast hc
          nlinarith
  -- Step 3: each scale
  set aw : ℕ → ℝ := fun j => Real.sqrt (A2 G d j w)
  set K : ℕ → Finset ℕ := fun j => (range n).filter (fun k => k + 1 < 2 ^ (j + 1))
  set β : ℕ → ℝ := fun j => (2 / 2 ^ j) * ∑ k ∈ K j, Real.sqrt (A2 G d j (z k))
  have s3 : ∑ k ∈ range n, ∑ j ∈ Ico 2 N,
      (if k + 1 < 2 ^ (j + 1) then gw G d (inD j) w (z k) else 0) ≤ ∑ j ∈ Ico 2 N, aw j * β j := by
    rw [sum_comm]
    refine sum_le_sum fun j hj => ?_
    have hj2 : 2 ≤ j := (mem_Ico.1 hj).1
    rw [← sum_filter]
    calc ∑ k ∈ K j, gw G d (inD j) w (z k)
        ≤ ∑ k ∈ K j, (2 / 2 ^ j) * (aw j * Real.sqrt (A2 G d j (z k))) :=
          sum_le_sum fun k _ => (dyadic_cut d hj2 w (z k)).trans
            (mul_le_mul_of_nonneg_left (cut_le_A d j w (z k)) (by positivity))
      _ = aw j * β j := by
          simp only [β]; rw [mul_sum, mul_sum]; exact sum_congr rfl fun k _ => by ring
  -- Step 4: Cauchy–Schwarz over the scales
  have s4 : ∑ j ∈ Ico 2 N, aw j * β j ≤
      Real.sqrt (∑ j ∈ Ico 2 N, aw j ^ 2) * Real.sqrt (∑ j ∈ Ico 2 N, β j ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have s5 : ∑ j ∈ Ico 2 N, aw j ^ 2 ≤ 4 * B := by
    have : ∑ j ∈ Ico 2 N, aw j ^ 2 = ∑ j ∈ Ico 2 N, A2 G d j w :=
      sum_congr rfl fun j _ => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    rw [this]; exact sum_A2_le d hB w
  -- Step 5: each scale's sum of squares
  have hb : ∀ j ∈ Ico 2 N, β j ^ 2 ≤ 48 * (1 / 2 : ℝ) ^ (j - 1) +
      8 * ∑ k ∈ range n, (1 / 2 : ℝ) ^ j * offJ G d j (z k) := by
    intro j hj
    have hj2 : 2 ≤ j := (mem_Ico.1 hj).1
    have hKc : ((K j).card : ℝ) ≤ 2 ^ (j + 1) := by
      have : K j ⊆ range (2 ^ (j + 1)) := by
        intro k hk; simp only [K, mem_filter, mem_range] at hk; rw [mem_range]; omega
      have := card_le_card this
      rw [card_range] at this
      exact_mod_cast this
    have hK0 : (0 : ℝ) ≤ (K j).card := by positivity
    have hcs : (∑ k ∈ K j, Real.sqrt (A2 G d j (z k))) ^ 2 ≤
        (K j).card * ∑ k ∈ K j, A2 G d j (z k) := by
      refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
      congr 1
      exact sum_congr rfl fun k _ => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    have hdiag : ∀ k, diagJ G d j (z k) ≤ 3 * (1 / 2 : ℝ) ^ (j - 1) := by
      intro k
      refine (diagJ_le hd hdeg (z k)).trans ?_
      have : j - 1 ≤ 2 ^ (j - 2) := by
        have := Nat.lt_two_pow_self (n := j - 2); omega
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) this
      linarith
    have hA : ∑ k ∈ K j, A2 G d j (z k) ≤
        2 ^ (j + 1) * (3 * (1 / 2 : ℝ) ^ (j - 1)) + ∑ k ∈ range n, offJ G d j (z k) := by
      have e : ∀ k, A2 G d j (z k) = diagJ G d j (z k) + offJ G d j (z k) := by
        intro k; unfold offJ; ring
      simp only [e, sum_add_distrib]
      have h1 : ∑ k ∈ K j, diagJ G d j (z k) ≤ (K j).card * (3 * (1 / 2 : ℝ) ^ (j - 1)) := by
        rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun k _ => hdiag k
      have h2 : ∑ k ∈ K j, offJ G d j (z k) ≤ ∑ k ∈ range n, offJ G d j (z k) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => offJ_nonneg d j _
      have h3 : (K j).card * (3 * (1 / 2 : ℝ) ^ (j - 1)) ≤
          2 ^ (j + 1) * (3 * (1 / 2 : ℝ) ^ (j - 1)) :=
        mul_le_mul_of_nonneg_right hKc (by positivity)
      linarith
    have hS0 : 0 ≤ ∑ k ∈ K j, A2 G d j (z k) := sum_nonneg fun k _ => sum_nonneg fun _ _ => sq_nonneg _
    have hfac : (2 / (2 : ℝ) ^ j) ^ 2 * 2 ^ (j + 1) = 8 * (1 / 2) ^ j := by
      rw [one_div_pow, pow_succ]; field_simp; ring
    calc β j ^ 2 = (2 / (2 : ℝ) ^ j) ^ 2 * (∑ k ∈ K j, Real.sqrt (A2 G d j (z k))) ^ 2 := by
          simp only [β]; ring
      _ ≤ (2 / (2 : ℝ) ^ j) ^ 2 * ((K j).card * ∑ k ∈ K j, A2 G d j (z k)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (2 / (2 : ℝ) ^ j) ^ 2 * (2 ^ (j + 1) * ∑ k ∈ K j, A2 G d j (z k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKc hS0) (by positivity)
      _ = 8 * (1 / 2 : ℝ) ^ j * ∑ k ∈ K j, A2 G d j (z k) := by rw [← hfac]; ring
      _ ≤ 8 * (1 / 2 : ℝ) ^ j * (2 ^ (j + 1) * (3 * (1 / 2 : ℝ) ^ (j - 1)) +
            ∑ k ∈ range n, offJ G d j (z k)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = 48 * (1 / 2 : ℝ) ^ (j - 1) + 8 * ∑ k ∈ range n, (1 / 2 : ℝ) ^ j * offJ G d j (z k) := by
          rw [← mul_sum]
          have : (1 / 2 : ℝ) ^ j * 2 ^ (j + 1) = 2 := by
            rw [one_div_pow, pow_succ]; field_simp
          linear_combination (24 * (1 / 2 : ℝ) ^ (j - 1)) * this
  have s6 : ∑ j ∈ Ico 2 N, β j ^ 2 ≤ 48 + 8 * X := by
    calc ∑ j ∈ Ico 2 N, β j ^ 2 ≤ ∑ j ∈ Ico 2 N, (48 * (1 / 2 : ℝ) ^ (j - 1) +
          8 * ∑ k ∈ range n, (1 / 2 : ℝ) ^ j * offJ G d j (z k)) := sum_le_sum hb
      _ = 48 * ∑ j ∈ Ico 2 N, (1 / 2 : ℝ) ^ (j - 1) + 8 * X := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm, hX]
          rfl
      _ ≤ 48 + 8 * X := by linarith [sum_half_pow_pred_le N]
  -- Step 6: combine
  have hsq : Real.sqrt (48 + 8 * X) ≤ 7 + 3 * Real.sqrt X := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have := Real.sq_sqrt hX0
    have := Real.sqrt_nonneg X
    nlinarith
  have h4B : Real.sqrt (4 * B) = 2 * Real.sqrt B := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s7 : Real.sqrt (∑ j ∈ Ico 2 N, aw j ^ 2) * Real.sqrt (∑ j ∈ Ico 2 N, β j ^ 2) ≤
      2 * Real.sqrt B * (7 + 3 * Real.sqrt X) := by
    rw [← h4B]
    exact mul_le_mul (Real.sqrt_le_sqrt s5) ((Real.sqrt_le_sqrt s6).trans hsq)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

end Walks
end CritFPTAS
