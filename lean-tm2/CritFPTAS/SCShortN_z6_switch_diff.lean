import CritFPTAS.SCShortDefs

/-!
# Proof of `z6_switch_diff` (`SCShortN_z6_switch_diff`, sorry-free)

Source: `proof/shortening.md:66, 95–101`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset Metric Filter Topology
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

/-! ## 1. `dpow`, polynomial absorption, `routeE`, `unionLen`, `unionLenFrom` -/

section GeomHelpers

variable {n : ℕ}

private lemma dpow_nonneg (n : ℕ) (x : ℝ) : 0 ≤ dpow n x := by
  unfold dpow; positivity

private lemma dpow_pos (n : ℕ) (x : ℝ) : 0 < dpow n x := by
  unfold dpow; positivity

private lemma dpow_zero (n : ℕ) : dpow n 0 = 1 := by
  simp [dpow]

private lemma dpow_add (n : ℕ) (x y : ℝ) : dpow n (x + y) = dpow n x * dpow n y := by
  unfold dpow
  have hd : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [neg_add, Real.rpow_add hd]

private lemma dpow_antitone (hd : 2 ≤ n + 1) {x y : ℝ} (h : x ≤ y) :
    dpow n y ≤ dpow n x := by
  unfold dpow
  have hd1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  exact Real.rpow_le_rpow_of_exponent_le hd1 (neg_le_neg h)

private lemma dpow_le_one (hd : 2 ≤ n + 1) {x : ℝ} (hx : 0 ≤ x) : dpow n x ≤ 1 := by
  simpa [dpow_zero] using dpow_antitone hd hx

private lemma dpow_nat_mul (n : ℕ) (x : ℝ) (k : ℕ) :
    dpow n (x * (k : ℝ)) = (dpow n x) ^ k := by
  unfold dpow
  have hd : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd]
  congr 1; ring

private lemma dpow_shift_le (hd : 2 ≤ n + 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {a b C : ℕ} (h : a ≤ b + C) :
    dpow n (α * (b : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ C * dpow n (α * (a : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have ha : α * (a : ℝ) ≤ α * (b : ℝ) + α * (C : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) + (C : ℝ) := by exact_mod_cast h
    nlinarith
  have h1 : dpow n (α * (b : ℝ)) * dpow n (α * (C : ℝ)) ≤ dpow n (α * (a : ℝ)) := by
    rw [← dpow_add]; exact dpow_antitone hd ha
  have hinv : ((n + 1 : ℕ) : ℝ) ^ (α * (C : ℝ)) * dpow n (α * (C : ℝ)) = 1 := by
    unfold dpow; rw [← Real.rpow_add hd0, add_neg_cancel, Real.rpow_zero]
  have hpow : ((n + 1 : ℕ) : ℝ) ^ (α * (C : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ C := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by nlinarith)
  calc dpow n (α * (b : ℝ))
      = ((n + 1 : ℕ) : ℝ) ^ (α * (C : ℝ)) * (dpow n (α * (b : ℝ)) * dpow n (α * (C : ℝ))) := by
          calc dpow n (α * (b : ℝ)) = 1 * dpow n (α * (b : ℝ)) := (one_mul _).symm
            _ = (((n + 1 : ℕ) : ℝ) ^ (α * (C : ℝ)) * dpow n (α * (C : ℝ))) *
                  dpow n (α * (b : ℝ)) := by rw [hinv]
            _ = _ := by ring
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ (α * (C : ℝ)) * dpow n (α * (a : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ C * dpow n (α * (a : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow (dpow_nonneg n _)

private lemma poly_mul_dpow_le (hd : 2 ≤ n + 1) {δ : ℝ} (hδ : 0 < δ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, (1 + (m : ℝ)) ^ p * dpow n (δ * (m : ℝ)) ≤ C := by
  have hd_gt : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  have hlog : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos hd_gt
  set c : ℝ := δ * Real.log ((n + 1 : ℕ) : ℝ)
  have hc : 0 < c := mul_pos hδ hlog
  set a : ℝ := c / ((p + 1 : ℕ) : ℝ)
  have ha : 0 < a := div_pos hc (by positivity)
  set K : ℝ := max 1 a⁻¹
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K ^ p, by positivity, fun m => ?_⟩
  have hlin : 1 + (m : ℝ) ≤ K * (1 + a * (m : ℝ)) := by
    have ha1 : 1 ≤ K * a := by
      have := le_max_right (1 : ℝ) a⁻¹
      have := mul_le_mul_of_nonneg_right this ha.le
      rwa [inv_mul_cancel₀ ha.ne'] at this
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hexp1 : 1 + a * (m : ℝ) ≤ Real.exp (a * (m : ℝ)) := by
    linarith [Real.add_one_le_exp (a * (m : ℝ))]
  have hexp2 : (1 + a * (m : ℝ)) ^ p ≤ Real.exp (c * (m : ℝ)) := by
    calc (1 + a * (m : ℝ)) ^ p
        ≤ (Real.exp (a * (m : ℝ))) ^ p := pow_le_pow_left₀ (by positivity) hexp1 p
      _ = Real.exp ((p : ℝ) * (a * (m : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (c * (m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hp : (p : ℝ) * a ≤ c := by
            dsimp [a]
            rw [mul_div_assoc']
            have : (p : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ p
            have h1 : (p : ℝ) * c ≤ ((p + 1 : ℕ) : ℝ) * c :=
              mul_le_mul_of_nonneg_right this hc.le
            exact (div_le_iff₀ (by positivity)).mpr (by linarith)
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg m)
  have hdpow : dpow n (δ * (m : ℝ)) = Real.exp (-(c * (m : ℝ))) := by
    unfold dpow
    have hdpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
    rw [Real.rpow_def_of_pos hdpos]
    congr 1; dsimp [c]; ring
  calc (1 + (m : ℝ)) ^ p * dpow n (δ * (m : ℝ))
      ≤ (K * (1 + a * (m : ℝ))) ^ p * Real.exp (-(c * (m : ℝ))) := by
          rw [hdpow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlin p) (by positivity)
    _ = K ^ p * ((1 + a * (m : ℝ)) ^ p * Real.exp (-(c * (m : ℝ)))) := by rw [mul_pow]; ring
    _ ≤ K ^ p * (Real.exp (c * (m : ℝ)) * Real.exp (-(c * (m : ℝ)))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp2 (by positivity)) (by positivity)
    _ = K ^ p := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma poly_dpow_absorb (hd : 2 ≤ n + 1) {α β : ℝ} (hαβ : α < β) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      (1 + (m : ℝ)) ^ p * dpow n (β * (m : ℝ)) ≤ C * dpow n (α * (m : ℝ)) := by
  obtain ⟨C, hC, h⟩ := poly_mul_dpow_le (n := n) hd (show 0 < β - α by linarith) p
  refine ⟨C, hC, fun m => ?_⟩
  have hsplit : β * (m : ℝ) = (β - α) * (m : ℝ) + α * (m : ℝ) := by ring
  rw [hsplit, dpow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h m) (dpow_nonneg n _)

private lemma routeE_card (z : Pos n) : (routeE z).card = z.length := by
  unfold routeE
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hi' : i < z.length := Finset.mem_range.mp hi
  have hj' : j < z.length := Finset.mem_range.mp hj
  have hlen := congrArg List.length hij
  simp only [List.length_take, min_eq_left (Nat.succ_le_of_lt hi'),
    min_eq_left (Nat.succ_le_of_lt hj')] at hlen
  omega

private lemma routeE_nil : routeE ([] : Pos n) = ∅ := by simp [routeE]

private lemma routeE_mono_prefix {u v : Pos n} (h : u <+: v) : routeE u ⊆ routeE v := by
  obtain ⟨t, rfl⟩ := h
  intro e he
  simp only [routeE, Finset.mem_image, Finset.mem_range] at he ⊢
  obtain ⟨k, hk, rfl⟩ := he
  refine ⟨k, by simp; omega, ?_⟩
  rw [List.take_append_of_le_length (by omega)]

private lemma prefix_take_eq {α : Type*} {u v : List α} (h : u <+: v) : v.take u.length = u := by
  obtain ⟨t, rfl⟩ := h; simp

private lemma routeE_append (u v : Pos n) :
    routeE (u ++ v) = routeE u ∪ (routeE v).image (u ++ ·) := by
  ext e
  simp only [routeE, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.length_append] at hk
    by_cases hku : k < u.length
    · left
      exact ⟨k, hku, (List.take_append_of_le_length (by omega)).symm⟩
    · right
      refine ⟨v.take (k + 1 - u.length), ⟨k - u.length, by omega, ?_⟩, ?_⟩
      · congr 1; omega
      · rw [List.take_append, List.take_of_length_le (l := u) (by omega)]
  · rintro (⟨k, hk, rfl⟩ | ⟨e', ⟨k, hk, rfl⟩, rfl⟩)
    · refine ⟨k, by rw [List.length_append]; omega, ?_⟩
      rw [List.take_append_of_le_length (by omega)]
    · refine ⟨u.length + k, by rw [List.length_append]; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le (l := u) (by omega),
        show u.length + k + 1 - u.length = k + 1 by omega]

private lemma routeE_mem_length_pos {z e : Pos n} (he : e ∈ routeE z) : 0 < e.length := by
  simp only [routeE, Finset.mem_image, Finset.mem_range] at he
  obtain ⟨k, hk, rfl⟩ := he
  rw [List.length_take]; omega

private lemma routeE_mem_length_le {z e : Pos n} (he : e ∈ routeE z) : e.length ≤ z.length := by
  simp only [routeE, Finset.mem_image, Finset.mem_range] at he
  obtain ⟨k, hk, rfl⟩ := he
  rw [List.length_take]; omega

private lemma disjoint_routeE_image (u : Pos n) (S : Finset (Pos n))
    (hS : ∀ e ∈ S, 0 < e.length) :
    Disjoint (routeE u) (S.image (u ++ ·)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have h1 := routeE_mem_length_le he1
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he2
  have h2 := hS e' he'
  rw [List.length_append] at h1
  omega

private lemma unionLen_singleton (z : Pos n) : unionLen [z] = z.length := by
  simp [unionLen, routeE_card]

private lemma unionLen_nil_cons (zs : List (Pos n)) : unionLen ([] :: zs) = unionLen zs := by
  simp [unionLen, routeE_nil]

private lemma unionLen_pair (z₁ z₂ : Pos n) :
    unionLen [z₁, z₂] = (routeE z₁ ∪ routeE z₂).card := by
  simp [unionLen]

private lemma unionLen_triple (z₁ z₂ z₃ : Pos n) :
    unionLen [z₁, z₂, z₃] = (routeE z₁ ∪ routeE z₂ ∪ routeE z₃).card := by
  simp [unionLen, Finset.union_assoc]

private lemma unionLen_pair_comm (z₁ z₂ : Pos n) : unionLen [z₁, z₂] = unionLen [z₂, z₁] := by
  rw [unionLen_pair, unionLen_pair, Finset.union_comm]

private lemma unionLen_pair_mono_right {z y a : Pos n} (h : y <+: a) :
    unionLen [z, y] ≤ unionLen [z, a] := by
  rw [unionLen_pair, unionLen_pair]
  exact Finset.card_le_card (Finset.union_subset_union_right (routeE_mono_prefix h))

private lemma unionLen_triple_mono_third {z q y a : Pos n} (h : y <+: a) :
    unionLen [z, q, y] ≤ unionLen [z, q, a] := by
  rw [unionLen_triple, unionLen_triple]
  exact Finset.card_le_card (Finset.union_subset_union_right (routeE_mono_prefix h))

private lemma unionLen_pair_eq_left_of_prefix {z y : Pos n} (h : y <+: z) :
    unionLen [z, y] = unionLen [z] := by
  rw [unionLen_pair, unionLen_singleton, Finset.union_eq_left.mpr (routeE_mono_prefix h),
    routeE_card]

private lemma unionLen_pair_eq_right_of_prefix {a z : Pos n} (h : a <+: z) :
    unionLen [a, z] = unionLen [z] := by
  rw [unionLen_pair_comm]; exact unionLen_pair_eq_left_of_prefix h

private lemma unionLen_triple_eq_pair_of_prefix_first {z q y : Pos n} (h : y <+: z) :
    unionLen [z, q, y] = unionLen [z, q] := by
  rw [unionLen_triple, unionLen_pair,
    Finset.union_eq_left.mpr ((routeE_mono_prefix h).trans Finset.subset_union_left)]

private lemma unionLen_triple_eq_pair_of_prefix_second {z q y : Pos n} (h : y <+: q) :
    unionLen [z, q, y] = unionLen [z, q] := by
  rw [unionLen_triple, unionLen_pair,
    Finset.union_eq_left.mpr ((routeE_mono_prefix h).trans Finset.subset_union_right)]

private lemma unionLen_triple_eq_tail_of_prefix {a z q : Pos n} (h : a <+: z) :
    unionLen [a, z, q] = unionLen [z, q] := by
  rw [unionLen_triple, unionLen_pair]
  congr 1
  ext e
  simp only [Finset.mem_union]
  constructor
  · rintro ((he | he) | he)
    · exact Or.inl (routeE_mono_prefix h he)
    · exact Or.inl he
    · exact Or.inr he
  · rintro (he | he)
    · exact Or.inl (Or.inr he)
    · exact Or.inr he

private lemma card_sdiff_routeE_le {r z q : Pos n} (hrz : r <+: z) (hrq : r <+: q) :
    (routeE q \ routeE z).card ≤ q.length - r.length := by
  have hsub : routeE q \ routeE z ⊆ routeE q \ routeE r :=
    Finset.sdiff_subset_sdiff Subset.rfl (routeE_mono_prefix hrz)
  calc (routeE q \ routeE z).card
      ≤ (routeE q \ routeE r).card := Finset.card_le_card hsub
    _ = (routeE q).card - (routeE r).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (routeE_mono_prefix hrq)]
    _ = q.length - r.length := by rw [routeE_card, routeE_card]

private lemma unionLen_pair_le_of_prefix {r z y : Pos n} (hrz : r <+: z) (hry : r <+: y) :
    unionLen [z, y] ≤ z.length + (y.length - r.length) := by
  rw [unionLen_pair]
  have h1 : routeE z ∪ routeE y = routeE z ∪ (routeE y \ routeE z) := by
    rw [Finset.union_sdiff_self_eq_union]
  rw [h1]
  calc (routeE z ∪ (routeE y \ routeE z)).card
      ≤ (routeE z).card + (routeE y \ routeE z).card := Finset.card_union_le _ _
    _ ≤ z.length + (y.length - r.length) := by
        rw [routeE_card]; exact Nat.add_le_add_left (card_sdiff_routeE_le hrz hry) _

private lemma unionLen_triple_le_of_prefixes {r₁ r₂ z q y : Pos n}
    (h1z : r₁ <+: z) (h1q : r₁ <+: q) (h2z : r₂ <+: z) (h2y : r₂ <+: y) :
    unionLen [z, q, y] ≤ z.length + (q.length - r₁.length) + (y.length - r₂.length) := by
  rw [unionLen_triple]
  have hsub : routeE z ∪ routeE q ∪ routeE y ⊆
      routeE z ∪ (routeE q \ routeE z) ∪ (routeE y \ routeE z) := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_sdiff] at he ⊢
    by_cases hz : e ∈ routeE z
    · exact Or.inl (Or.inl hz)
    · rcases he with (h | h) | h
      · exact absurd h hz
      · exact Or.inl (Or.inr ⟨h, hz⟩)
      · exact Or.inr ⟨h, hz⟩
  calc (routeE z ∪ routeE q ∪ routeE y).card
      ≤ (routeE z ∪ (routeE q \ routeE z) ∪ (routeE y \ routeE z)).card :=
          Finset.card_le_card hsub
    _ ≤ (routeE z ∪ (routeE q \ routeE z)).card + (routeE y \ routeE z).card :=
          Finset.card_union_le _ _
    _ ≤ (routeE z).card + (routeE q \ routeE z).card + (routeE y \ routeE z).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ z.length + (q.length - r₁.length) + (y.length - r₂.length) := by
          rw [routeE_card]
          exact Nat.add_le_add
            (Nat.add_le_add_left (card_sdiff_routeE_le h1z h1q) _)
            (card_sdiff_routeE_le h2z h2y)

private lemma unionLen_triple_perm_le {r₁ r₂ z q a : Pos n}
    (h1z : r₁ <+: z) (h1q : r₁ <+: q) (h2z : r₂ <+: z) (h2a : r₂ <+: a) :
    unionLen [a, z, q] ≤ z.length + (q.length - r₁.length) + (a.length - r₂.length) := by
  have heq : unionLen [a, z, q] = unionLen [z, q, a] := by
    rw [unionLen_triple, unionLen_triple]
    congr 1; ext e; simp only [Finset.mem_union]; tauto
  rw [heq]
  exact unionLen_triple_le_of_prefixes h1z h1q h2z h2a

private lemma unionLen_triple_le_of_unionLenFrom {r u z q y : Pos n}
    (hru : r <+: u) (hrz : r <+: z) (huq : u <+: q) (huy : u <+: y) :
    unionLen [z, q, y] ≤ z.length + (u.length - r.length) + unionLenFrom u [q, y] := by
  rw [unionLen_triple]
  have hqeq : q = u ++ q.drop u.length := (List.take_append_drop u.length q).symm.trans (by
    rw [prefix_take_eq huq])
  have hyeq : y = u ++ y.drop u.length := (List.take_append_drop u.length y).symm.trans (by
    rw [prefix_take_eq huy])
  have hsub : routeE z ∪ routeE q ∪ routeE y ⊆
      routeE z ∪ (routeE u \ routeE z) ∪
        ((routeE (q.drop u.length) ∪ routeE (y.drop u.length)).image (u ++ ·)) := by
    intro e he
    by_cases hz : e ∈ routeE z
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz)
    · simp only [Finset.mem_union] at he
      rcases he with (h | h) | h
      · exact absurd h hz
      · rw [hqeq, routeE_append] at h
        rcases Finset.mem_union.mp h with hu | hdrop
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, hz⟩))
        · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hdrop
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨e', Finset.mem_union_left _ he', rfl⟩)
      · rw [hyeq, routeE_append] at h
        rcases Finset.mem_union.mp h with hu | hdrop
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, hz⟩))
        · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hdrop
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨e', Finset.mem_union_right _ he', rfl⟩)
  calc (routeE z ∪ routeE q ∪ routeE y).card
      ≤ (routeE z ∪ (routeE u \ routeE z) ∪
          ((routeE (q.drop u.length) ∪ routeE (y.drop u.length)).image (u ++ ·))).card :=
          Finset.card_le_card hsub
    _ ≤ (routeE z ∪ (routeE u \ routeE z)).card +
          ((routeE (q.drop u.length) ∪ routeE (y.drop u.length)).image (u ++ ·)).card :=
          Finset.card_union_le _ _
    _ ≤ (routeE z).card + (routeE u \ routeE z).card +
          (routeE (q.drop u.length) ∪ routeE (y.drop u.length)).card :=
          Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
    _ ≤ z.length + (u.length - r.length) + unionLenFrom u [q, y] := by
          rw [routeE_card]
          have huf : (routeE (q.drop u.length) ∪ routeE (y.drop u.length)).card =
              unionLenFrom u [q, y] := by simp [unionLenFrom, unionLen]
          rw [huf]
          exact Nat.add_le_add_right (Nat.add_le_add_left (card_sdiff_routeE_le hrz hru) _) _

private lemma unionLen_triple_perm_le_of_unionLenFrom {r u z a q : Pos n}
    (hru : r <+: u) (hrz : r <+: z) (hua : u <+: a) (huq : u <+: q) :
    unionLen [a, z, q] ≤ z.length + (u.length - r.length) + unionLenFrom u [a, q] := by
  have h1 : unionLen [a, z, q] = unionLen [z, a, q] := by
    rw [unionLen_triple, unionLen_triple]; congr 1; ext e; simp only [Finset.mem_union]; tauto
  rw [h1]
  exact unionLen_triple_le_of_unionLenFrom hru hrz hua huq

private lemma unionLenFrom_singleton {v q : Pos n} (hv : v <+: q) :
    unionLenFrom v [q] = q.length - v.length := by
  simp [unionLenFrom, unionLen, routeE_card]

private lemma unionLenFrom_self_left {a q : Pos n} :
    unionLenFrom a [a, q] = q.length - a.length := by
  simp [unionLenFrom, unionLen, routeE_nil, routeE_card]

private lemma unionLenFrom_le_sum (v a q : Pos n) :
    unionLenFrom v [a, q] ≤ (a.length - v.length) + (q.length - v.length) := by
  simp only [unionLenFrom, List.map_cons, List.map_nil, unionLen, List.foldr_cons, List.foldr_nil,
    Finset.union_empty]
  calc (routeE (a.drop v.length) ∪ routeE (q.drop v.length)).card
      ≤ (routeE (a.drop v.length)).card + (routeE (q.drop v.length)).card :=
          Finset.card_union_le _ _
    _ = (a.length - v.length) + (q.length - v.length) := by
          rw [routeE_card, routeE_card, List.length_drop, List.length_drop]

private lemma unionLenFrom_ge_left (v a q : Pos n) :
    a.length - v.length ≤ unionLenFrom v [a, q] := by
  simp only [unionLenFrom, List.map_cons, List.map_nil, unionLen, List.foldr_cons, List.foldr_nil,
    Finset.union_empty]
  calc a.length - v.length = (routeE (a.drop v.length)).card := by
        rw [routeE_card, List.length_drop]
    _ ≤ (routeE (a.drop v.length) ∪ routeE (q.drop v.length)).card :=
        Finset.card_le_card Finset.subset_union_left

private lemma unionLenFrom_step {v s a q : Pos n} (ha : v ++ s <+: a) (hq : v ++ s <+: q) :
    unionLenFrom v [a, q] = s.length + unionLenFrom (v ++ s) [a, q] := by
  have ha' : a.drop v.length = s ++ a.drop (v ++ s).length := by
    obtain ⟨t, rfl⟩ := ha
    simp [List.append_assoc]
  have hq' : q.drop v.length = s ++ q.drop (v ++ s).length := by
    obtain ⟨t, rfl⟩ := hq
    simp [List.append_assoc]
  simp only [unionLenFrom, List.map_cons, List.map_nil, unionLen, List.foldr_cons, List.foldr_nil,
    Finset.union_empty, ha', hq', routeE_append]
  set S := routeE (a.drop (v ++ s).length) ∪ routeE (q.drop (v ++ s).length)
  have hunion : routeE s ∪ (routeE (a.drop (v ++ s).length)).image (s ++ ·) ∪
      (routeE s ∪ (routeE (q.drop (v ++ s).length)).image (s ++ ·)) =
      routeE s ∪ S.image (s ++ ·) := by
    ext e
    simp only [S, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h | ⟨x, hx, rfl⟩) | (h | ⟨x, hx, rfl⟩))
      · exact Or.inl h
      · exact Or.inr ⟨x, Or.inl hx, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, Or.inr hx, rfl⟩
    · rintro (h | ⟨x, hx | hx, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
  rw [hunion, Finset.card_union_of_disjoint, routeE_card, Finset.card_image_of_injective]
  · intro x y hxy; exact List.append_cancel_left hxy
  · refine disjoint_routeE_image s S fun e he => ?_
    rcases Finset.mem_union.mp he with h | h
    · exact routeE_mem_length_pos h
    · exact routeE_mem_length_pos h

private lemma unionLen_le_add_last_piece {r z q : Pos n} (hrz : r <+: z) (hrq : r <+: q)
    (xs : List (Pos n)) :
    unionLen (z :: q :: xs) ≤ unionLen (z :: xs) + (q.length - r.length) := by
  set U := xs.foldr (fun x acc => routeE x ∪ acc) ∅
  change (routeE z ∪ (routeE q ∪ U)).card ≤ (routeE z ∪ U).card + (q.length - r.length)
  have hsub : routeE z ∪ (routeE q ∪ U) ⊆ (routeE z ∪ U) ∪ (routeE q \ routeE z) := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_sdiff] at he ⊢
    by_cases hz : e ∈ routeE z
    · exact Or.inl (Or.inl hz)
    · rcases he with h | h | h
      · exact absurd h hz
      · exact Or.inr ⟨h, hz⟩
      · exact Or.inl (Or.inr h)
  calc (routeE z ∪ (routeE q ∪ U)).card
      ≤ ((routeE z ∪ U) ∪ (routeE q \ routeE z)).card := Finset.card_le_card hsub
    _ ≤ (routeE z ∪ U).card + (routeE q \ routeE z).card := Finset.card_union_le _ _
    _ ≤ (routeE z ∪ U).card + (q.length - r.length) :=
        Nat.add_le_add_left (card_sdiff_routeE_le hrz hrq) _

private lemma unionLen_triple_last_piece {r z q y : Pos n} (hrz : r <+: z) (hrq : r <+: q) :
    unionLen [z, q, y] ≤ unionLen [z, y] + (q.length - r.length) :=
  unionLen_le_add_last_piece hrz hrq [y]

private lemma unionLen_switch_last_piece {r a z q : Pos n} (hrz : r <+: z) (hrq : r <+: q) :
    unionLen [a, z, q] ≤ unionLen [a, z] + (q.length - r.length) := by
  have h1 : unionLen [a, z, q] = unionLen [z, q, a] := by
    rw [unionLen_triple, unionLen_triple]; congr 1; ext e; simp only [Finset.mem_union]; tauto
  have h2 : unionLen [a, z] = unionLen [z, a] := unionLen_pair_comm a z
  rw [h1, h2]
  exact unionLen_triple_last_piece hrz hrq

private lemma unionLen_ge_first (z : Pos n) (xs : List (Pos n)) :
    z.length ≤ unionLen (z :: xs) := by
  change z.length ≤ (routeE z ∪ xs.foldr (fun x acc => routeE x ∪ acc) ∅).card
  rw [← routeE_card z]
  exact Finset.card_le_card Finset.subset_union_left

private lemma unionLen_ge_second (a z : Pos n) (xs : List (Pos n)) :
    z.length ≤ unionLen (a :: z :: xs) := by
  change z.length ≤ (routeE a ∪ (routeE z ∪ xs.foldr (fun x acc => routeE x ∪ acc) ∅)).card
  rw [← routeE_card z]
  exact Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_right)

end GeomHelpers

/-! ## 2. Tree, `promAt`, `shortAt`, `cutAt`, layout, `stopSet`, and `lastC` bounds -/

section TreeHelpers

variable {n : ℕ}

private lemma mem_nodes_iff_sub :
    ∀ (T : PTree n) (γ : Pos n), γ ∈ nodes T ↔ ∃ c, T.sub γ = some (node c)
  | .leaf, [] => by simp [nodes, PTree.sub]
  | .leaf, _ :: _ => by simp [nodes, PTree.sub]
  | .node c, [] => by simp [nodes, PTree.sub]
  | .node c, i :: γ => by
      simp only [nodes, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq, PTree.sub]
      constructor
      · rintro ⟨j, δ, hδ, rfl, rfl⟩
        exact (mem_nodes_iff_sub (c j) δ).1 hδ
      · intro h
        exact ⟨i, γ, (mem_nodes_iff_sub (c i) γ).2 h, rfl, rfl⟩

private lemma mem_leaves_iff_sub :
    ∀ (T : PTree n) (γ : Pos n), γ ∈ leaves T ↔ T.sub γ = some leaf
  | .leaf, [] => by simp [leaves, PTree.sub]
  | .leaf, _ :: _ => by simp [leaves, PTree.sub]
  | .node c, [] => by simp [leaves, PTree.sub]
  | .node c, i :: γ => by
      simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        List.cons.injEq, PTree.sub]
      constructor
      · rintro ⟨j, δ, hδ, rfl, rfl⟩
        exact (mem_leaves_iff_sub (c j) δ).1 hδ
      · intro h
        exact ⟨i, γ, (mem_leaves_iff_sub (c i) γ).2 h, rfl, rfl⟩

private lemma mem_nodes_of_sub {T s : PTree n} {r δ : Pos n} (hsub : T.sub r = some s) :
    r ++ δ ∈ nodes T ↔ δ ∈ nodes s := by
  rw [mem_nodes_iff_sub, mem_nodes_iff_sub, sub_append r δ hsub]

private lemma mem_leaves_of_sub {T s : PTree n} {r δ : Pos n} (hsub : T.sub r = some s) :
    r ++ δ ∈ leaves T ↔ δ ∈ leaves s := by
  rw [mem_leaves_iff_sub, mem_leaves_iff_sub, sub_append r δ hsub]

private lemma length_lt_mx_of_mem_nodes {T : PTree n} {γ : Pos n} (h : γ ∈ nodes T) :
    γ.length < T.mx := by
  obtain ⟨c, hc⟩ := (mem_nodes_iff_sub T γ).1 h
  have h1 := length_add_mx_sub_le γ hc
  have h2 := mn_le_mx (node c)
  have h3 := one_le_mn_node c
  omega

private lemma length_le_mx_of_mem_leaves {T : PTree n} {γ : Pos n} (h : γ ∈ leaves T) :
    γ.length ≤ T.mx := by
  have hc := (mem_leaves_iff_sub T γ).1 h
  have h1 := length_add_mx_sub_le γ hc
  omega

private lemma mn_le_length_of_mem_leaves :
    ∀ (T : PTree n) (γ : Pos n), γ ∈ leaves T → T.mn ≤ γ.length
  | .leaf, [], _ => le_rfl
  | .leaf, _ :: _, h => by simp [leaves] at h
  | .node c, [], h => by simp [leaves] at h
  | .node c, i :: γ, h => by
      rw [mem_leaves_iff_sub, sub_cons, ← mem_leaves_iff_sub] at h
      have h1 := mn_le_length_of_mem_leaves (c i) γ h
      have h2 := mn_node_le c i
      simp; omega

private lemma prom_promAt : ∀ (T : PTree n) (st : Pos n → Bool), Prom T (promAt T st)
  | .leaf, _ => Prom.refl _
  | .node c, st => by
      unfold promAt
      split_ifs with h
      · obtain ⟨i, hi, _⟩ := h
        have hci : c i = leaf := by cases h' : c i <;> simp_all [isLeaf]
        exact Prom.cut c i hci
      · exact Prom.node c _ (fun i => prom_promAt (c i) _)

private lemma nodes_promAt_subset :
    ∀ (T : PTree n) (st : Pos n → Bool), nodes (promAt T st) ⊆ nodes T
  | .leaf, _ => by simp [promAt, nodes]
  | .node c, st => by
      unfold promAt
      split_ifs
      · simp [nodes]
      · intro γ hγ
        simp only [nodes, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image] at hγ ⊢
        rcases hγ with rfl | ⟨i, δ, hδ, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, δ, nodes_promAt_subset (c i) _ hδ, rfl⟩

private lemma TFeas_promAt {T0 : PTree n} {σu : Bool} {σs st : Pos n → Bool}
    (h : TFeas T0 σu σs) : TFeas (promAt T0 st) σu σs :=
  ⟨h.1, fun γ hγ => h.2 γ (nodes_promAt_subset T0 st hγ)⟩

private lemma shortAt_false (b : ℕ) : ∀ (T : PTree n), shortAt b T (fun _ => false) = T
  | .leaf => rfl
  | .node c => by
      simp only [shortAt, Bool.false_eq_true, ↓reduceIte]
      congr 1; funext i; exact shortAt_false b (c i)

private lemma promAt_congr_on_leaves :
    ∀ (T : PTree n) (st₁ st₂ : Pos n → Bool),
      (∀ e ∈ leaves T, st₁ e = st₂ e) → promAt T st₁ = promAt T st₂
  | .leaf, _, _, _ => rfl
  | .node c, st₁, st₂, h => by
      have heq_leaf : ∀ i : Fin (n + 1), isLeaf (c i) = true → st₁ [i] = st₂ [i] := by
        intro i hi
        have hci : c i = leaf := by cases h' : c i <;> simp_all [isLeaf]
        apply h [i]
        rw [mem_leaves_iff_sub]; simp [PTree.sub, hci]
      have hcond : (∃ i, isLeaf (c i) = true ∧ st₁ [i] = true) ↔
          (∃ i, isLeaf (c i) = true ∧ st₂ [i] = true) :=
        exists_congr fun i => and_congr_right fun hi => by rw [heq_leaf i hi]
      unfold promAt
      rw [if_congr hcond rfl rfl]
      split_ifs
      · rfl
      · congr 1; funext i
        refine promAt_congr_on_leaves (c i) _ _ fun e he => h (i :: e) ?_
        rw [mem_leaves_iff_sub] at he ⊢; simpa [PTree.sub] using he

private lemma promAt_node_of_two_le {c : Fin (n + 1) → PTree n} (h2 : 2 ≤ (node c).mn)
    (st : Pos n → Bool) :
    promAt (node c) st = node (fun i => promAt (c i) (fun δ => st (i :: δ))) := by
  conv_lhs => unfold promAt
  rw [if_neg]
  rintro ⟨i, hi, _⟩
  have hci : c i = leaf := by cases h' : c i <;> simp_all [isLeaf]
  have := mn_cut hci
  omega

private lemma sub_promAt_of_prefix_mn_ge_two :
    ∀ (u : Pos n) (T : PTree n) (st : Pos n → Bool) (su : PTree n),
      T.sub u = some su →
      (∀ k < u.length, ∀ s, T.sub (u.take k) = some s → 2 ≤ s.mn) →
      (promAt T st).sub u = some (promAt su (fun δ => st (u ++ δ)))
  | [], T, st, su, hsub, _ => by
      rw [sub_nil] at hsub; cases hsub; simp
  | i :: u, .leaf, _, _, hsub, _ => by simp [PTree.sub] at hsub
  | i :: u, .node c, st, su, hsub, hpre => by
      have h2 : 2 ≤ (node c).mn := hpre 0 (by simp) (node c) rfl
      rw [promAt_node_of_two_le h2, sub_cons]
      rw [sub_cons] at hsub
      refine sub_promAt_of_prefix_mn_ge_two u (c i) (fun δ => st (i :: δ)) su hsub fun k hk s hs => ?_
      exact hpre (k + 1) (by simp; omega) s (by simpa [PTree.sub] using hs)

private lemma sub_shortAt_of_no_strict_stop (b : ℕ) :
    ∀ (u : Pos n) (T : PTree n) (stopped : Pos n → Bool) (su : PTree n),
      T.sub u = some su →
      (∀ k < u.length, stopped (u.take k) = false) →
      (shortAt b T stopped).sub u = some (shortAt b su (fun δ => stopped (u ++ δ)))
  | [], T, stopped, su, hsub, _ => by
      rw [sub_nil] at hsub; cases hsub; simp
  | i :: u, .leaf, _, _, hsub, _ => by simp [PTree.sub] at hsub
  | i :: u, .node c, stopped, su, hsub, hno => by
      have h0 : stopped [] = false := hno 0 (by simp)
      simp only [shortAt, h0, Bool.false_eq_true, ↓reduceIte, sub_cons]
      rw [sub_cons] at hsub
      refine sub_shortAt_of_no_strict_stop b u (c i) (fun δ => stopped (i :: δ)) su hsub
        fun k hk => ?_
      simpa using hno (k + 1) (by simp; omega)

private lemma shortAt_eq_self_of_no_stop (b : ℕ) :
    ∀ (T : PTree n) (stopped : Pos n → Bool),
      (∀ δ, stopped δ = false) → shortAt b T stopped = T
  | .leaf, _, _ => rfl
  | .node c, stopped, hno => by
      simp only [shortAt, hno [], Bool.false_eq_true, ↓reduceIte]
      congr 1; funext i
      exact shortAt_eq_self_of_no_stop b (c i) _ (fun δ => hno (i :: δ))

private lemma short_shortAt (b : ℕ) :
    ∀ (k : ℕ) (T : PTree n) (stopped : Pos n → Bool),
      (∀ δ, δ.length < k → stopped δ = false) →
      (∀ δ s, T.sub δ = some s → stopped δ = true → b + 1 ≤ s.mn) →
      Short b k T (shortAt b T stopped)
  | 0, .leaf, _, _, _ => Short.refl 0 leaf
  | 0, .node c, stopped, _, hmn => by
      unfold shortAt
      split_ifs with h0
      · exact Short.stop (node c) (hmn [] (node c) rfl h0)
      · exact Short.node0 c _ fun i =>
          short_shortAt b 0 (c i) (fun δ => stopped (i :: δ)) (fun _ h => by omega)
            (fun δ s hs hst => hmn (i :: δ) s (by simpa [PTree.sub] using hs) hst)
  | k + 1, .leaf, _, _, _ => Short.refl (k + 1) leaf
  | k + 1, .node c, stopped, hlt, hmn => by
      have h0 : stopped [] = false := hlt [] (by simp)
      simp only [shortAt, h0, Bool.false_eq_true, ↓reduceIte]
      exact Short.nodeS k c _ fun i =>
        short_shortAt b k (c i) (fun δ => stopped (i :: δ))
          (fun δ hδ => hlt (i :: δ) (by simp; omega))
          (fun δ s hs hst => hmn (i :: δ) s (by simpa [PTree.sub] using hs) hst)

private lemma leaf_shortAt_mem_or_stopped (b : ℕ) :
    ∀ (T : PTree n) (stopped : Pos n → Bool) (q : Pos n),
      q ∈ leaves (shortAt b T stopped) →
      q ∈ leaves T ∨ ∃ y : Pos n, y <+: q ∧ stopped y = true
  | .leaf, _, q, hq => Or.inl hq
  | .node c, stopped, q, hq => by
      unfold shortAt at hq
      split_ifs at hq with h0
      · exact Or.inr ⟨[], List.nil_prefix, h0⟩
      · cases q with
        | nil => simp [leaves] at hq
        | cons i q' =>
            rw [mem_leaves_iff_sub, sub_cons, ← mem_leaves_iff_sub] at hq
            rcases leaf_shortAt_mem_or_stopped b (c i) (fun δ => stopped (i :: δ)) q' hq with h | ⟨y, hy, hsy⟩
            · left
              rw [mem_leaves_iff_sub, sub_cons, ← mem_leaves_iff_sub]; exact h
            · right
              exact ⟨i :: y, List.cons_prefix_cons.mpr ⟨rfl, hy⟩, hsy⟩

private lemma sub_cutAt_self :
    ∀ (T : PTree n) (a : Pos n) (sa : PTree n),
      T.sub a = some sa → (cutAt T a).sub a = some leaf
  | T, [], _, _ => by simp [cutAt]
  | .leaf, _ :: _, _, h => by simp [PTree.sub] at h
  | .node c, i :: a, sa, h => by
      simp only [cutAt, sub_cons, ↓reduceIte]
      exact sub_cutAt_self (c i) a sa h

private lemma sub_cutAt_incomp :
    ∀ (T : PTree n) (a u : Pos n),
      ¬ (u <+: a) → ¬ (a <+: u) → (cutAt T a).sub u = T.sub u
  | _, [], _, _, hau => absurd List.nil_prefix hau
  | _, _, [], hua, _ => absurd List.nil_prefix hua
  | .leaf, _ :: _, _ :: _, _, _ => by simp [cutAt, PTree.sub]
  | .node c, i :: a, j :: u, hua, hau => by
      simp only [cutAt, sub_cons]
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl]
        refine sub_cutAt_incomp (c j) a u (fun h => hua (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          (fun h => hau (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
      · rw [if_neg hji]

private lemma sub_cutAt_prefix :
    ∀ (T : PTree n) (a u : Pos n) (su : PTree n),
      u <+: a → T.sub u = some su →
      (cutAt T a).sub u = some (cutAt su (a.drop u.length))
  | T, a, [], su, _, hsub => by
      rw [sub_nil] at hsub; cases hsub; simp
  | .leaf, _, _ :: _, _, _, hsub => by simp [PTree.sub] at hsub
  | .node c, [], _ :: _, _, hua, _ => by simp at hua
  | .node c, i :: a, j :: u, su, hua, hsub => by
      obtain ⟨rfl, hua'⟩ := List.cons_prefix_cons.mp hua
      simp only [cutAt, sub_cons, ↓reduceIte, List.length_cons, List.drop_succ_cons]
      exact sub_cutAt_prefix (c j) a u su hua' hsub

private lemma val_congr_on_leaves :
    ∀ (s : PTree n) (f₁ f₂ : Pos n → ℝ),
      (∀ e ∈ leaves s, f₁ e = f₂ e) → Bridge.val s f₁ = Bridge.val s f₂
  | .leaf, f₁, f₂, h => h [] (by simp [leaves])
  | .node c, f₁, f₂, h => by
      simp only [Bridge.val]
      congr 1; funext i
      refine val_congr_on_leaves (c i) _ _ fun e he => h (i :: e) ?_
      rw [mem_leaves_iff_sub] at he ⊢; simpa [PTree.sub] using he

private lemma tvO_self {T : PTree n} {σ : Pos n → Bool} {a : Pos n} {pa : ℝ} {sa : PTree n}
    (hsub : T.sub a = some sa) : tvO T σ a pa a = pa := by
  unfold tvO Bridge.occ
  rw [sub_cutAt_self T a sa hsub]
  simp [Bridge.val]

private lemma tvO_eq_tv_of_incomp {T : PTree n} {σ : Pos n → Bool} {a u : Pos n} {pa : ℝ}
    (hua : ¬ (u <+: a)) (hau : ¬ (a <+: u)) : tvO T σ a pa u = tv T σ u := by
  unfold tvO tv Bridge.occ
  rw [sub_cutAt_incomp T a u hua hau]
  cases T.sub u with
  | none => rfl
  | some s =>
      refine val_congr_on_leaves s _ _ fun δ _ => ?_
      have hne : u ++ δ ≠ a := fun h => hua ⟨δ, h⟩
      simp [hne]

private lemma tf_mem01 (hd : 2 ≤ n + 1) (T : PTree n) (σ : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 1) (u : Pos n) :
    0 ≤ tf T σ ov u ∧ tf T σ ov u ≤ 1 := by
  have hsp : ∀ δ, 0 ≤ sp σ δ ∧ sp σ δ ≤ 1 := fun δ => by
    unfold sp bv; split_ifs <;> norm_num
  cases ov with
  | none => exact Bridge.occ_mem hd T hsp u
  | some p =>
      rcases p with ⟨a, pa⟩
      obtain ⟨hpa0, hpa1⟩ := hov a pa rfl
      unfold tf tvO
      refine Bridge.occ_mem hd (cutAt T a) (fun δ => ?_) u
      split_ifs
      · exact ⟨hpa0, hpa1⟩
      · exact hsp δ

private lemma pN_mem01 (hd : 2 ≤ n + 1) : 0 ≤ pN n ∧ pN n ≤ 1 := by
  unfold pN
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩

/-! ### Layout (`layoutT0`, `regRootsT0`, `isRegOf`, `StopOK`) helpers -/

private lemma mem_pathsLen :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen (n := n) k ↔ p.length = k
  | 0, [] => by simp [SC.Phi.Layout2.pathsLen]
  | 0, _ :: _ => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, [] => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, i :: p => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨j, q, hq, rfl, rfl⟩
        rw [(mem_pathsLen k q).1 hq]
      · intro h
        exact ⟨i, p, (mem_pathsLen k p).2 (by omega), rfl, rfl⟩

private lemma layoutAux_eq_unfold {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (f : ℕ) (t : PTree n), t.mx ≤ f →
      SC.Phi.Layout2.layoutAux L b f t =
        if L + b + 2 ≤ t.mn then
          ([], PieceKind.regular) :: (SC.Phi.Layout2.pathsLen L).flatMap fun p =>
            match t.sub p with
            | some s => (SC.Phi.Layout2.layoutT0 L b s).map fun q => (p ++ q.1, q.2)
            | none => []
        else [([], PieceKind.last)]
  | 0, t, hmx => by
      have hmn : t.mn = 0 := by have := mn_le_mx t; omega
      simp [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, hmn]
  | f + 1, t, hmx => by
      unfold SC.Phi.Layout2.layoutAux
      simp only [hL, true_and]
      split_ifs with hreg
      · congr 1
        refine List.flatMap_congr fun p hp => ?_
        have hpL : p.length = L := (mem_pathsLen L p).1 hp
        cases hs : t.sub p with
        | none => rfl
        | some s =>
            have hsmx : s.mx ≤ f := by
              have := length_add_mx_sub_le p hs; omega
            have heq1 := layoutAux_eq_unfold (b := b) hL f s hsmx
            have heq2 := layoutAux_eq_unfold (b := b) hL s.mx s le_rfl
            dsimp only; congr 1; exact heq1.trans heq2.symm
      · rfl

private lemma layoutT0_unfold {L b : ℕ} (hL : 1 ≤ L) (t : PTree n) :
    SC.Phi.Layout2.layoutT0 L b t =
      if L + b + 2 ≤ t.mn then
        ([], PieceKind.regular) :: (SC.Phi.Layout2.pathsLen L).flatMap fun p =>
          match t.sub p with
          | some s => (SC.Phi.Layout2.layoutT0 L b s).map fun q => (p ++ q.1, q.2)
          | none => []
      else [([], PieceKind.last)] :=
  layoutAux_eq_unfold hL t.mx t le_rfl

private lemma mem_regRootsT0_iff (L b : ℕ) (T0 : PTree n) (v : Pos n) :
    v ∈ regRootsT0 L b T0 ↔ (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
  simp [regRootsT0]

private lemma mem_layoutT0_props {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (m : ℕ) (t : PTree n), t.mx ≤ m →
      ∀ (v : Pos n) (kind : PieceKind), (v, kind) ∈ SC.Phi.Layout2.layoutT0 L b t →
        L ∣ v.length ∧
        (∃ sv, t.sub v = some sv ∧ (kind = .regular ↔ L + b + 2 ≤ sv.mn)) ∧
        (∀ j, j * L < v.length → (v.take (j * L), PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b t) ∧
        (kind = .last → ∀ u, v <+: u → (u, PieceKind.regular) ∉ SC.Phi.Layout2.layoutT0 L b t) ∧
        (∀ kind', (v, kind') ∈ SC.Phi.Layout2.layoutT0 L b t → kind' = kind) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t hm v kind hmem
    rw [layoutT0_unfold hL t] at hmem
    split_ifs at hmem with hreg
    · simp only [List.mem_cons, Prod.mk.injEq, List.mem_flatMap] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨p, hp, hmem_p⟩
      · refine ⟨dvd_zero L, ⟨t, sub_nil t, by simp [hreg]⟩, fun j hj => by simp at hj,
          (fun h => by cases h), fun kind' h' => ?_⟩
        rw [layoutT0_unfold hL t, if_pos hreg] at h'
        simp only [List.mem_cons, Prod.mk.injEq, List.mem_flatMap] at h'
        rcases h' with ⟨_, rfl⟩ | ⟨p, hp, h'⟩
        · rfl
        · exfalso
          have hpL : p.length = L := (mem_pathsLen L p).1 hp
          cases hs : t.sub p with
          | none => simp [hs] at h'
          | some s =>
              simp only [hs, List.mem_map, Prod.mk.injEq] at h'
              obtain ⟨q, _, hnil, _⟩ := h'
              have := congrArg List.length hnil
              simp [hpL] at this; omega
      · have hpL : p.length = L := (mem_pathsLen L p).1 hp
        cases hs : t.sub p with
        | none => simp [hs] at hmem_p
        | some s =>
            simp only [hs, List.mem_map, Prod.mk.injEq] at hmem_p
            obtain ⟨⟨q, kq⟩, hq_mem, rfl, rfl⟩ := hmem_p
            have hsmx : s.mx < m := by have := length_add_mx_sub_le p hs; omega
            obtain ⟨hdvd, ⟨sv, hsv, hkind⟩, hanc, hlast, huniq⟩ := ih s.mx hsmx s le_rfl q kq hq_mem
            refine ⟨?_, ⟨sv, by rw [sub_append p q hs]; exact hsv, hkind⟩, ?_, ?_, ?_⟩
            · rw [List.length_append, hpL]; exact dvd_add dvd_rfl hdvd
            · intro j hj
              rw [layoutT0_unfold hL t, if_pos hreg]
              cases j with
              | zero => simp
              | succ j' =>
                  rw [List.mem_cons]; right
                  refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
                  rw [hs]
                  have hlt : j' * L < q.length := by
                    rw [List.length_append, hpL] at hj; nlinarith
                  have htake : (p ++ q).take ((j' + 1) * L) = p ++ q.take (j' * L) := by
                    rw [List.take_append, hpL, show (j' + 1) * L - L = j' * L by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel],
                      List.take_of_length_le (by rw [hpL]; nlinarith)]
                  rw [htake]
                  exact List.mem_map.mpr ⟨(q.take (j' * L), .regular), hanc j' hlt, rfl⟩
            · intro hkl u hu hu_mem
              rw [layoutT0_unfold hL t, if_pos hreg] at hu_mem
              simp only [List.mem_cons, Prod.mk.injEq, List.mem_flatMap] at hu_mem
              rcases hu_mem with ⟨rfl, _⟩ | ⟨p', hp', hu'⟩
              · have := hu.length_le; rw [List.length_append, hpL] at this; simp at this; omega
              · have hp'L : p'.length = L := (mem_pathsLen L p').1 hp'
                cases hs' : t.sub p' with
                | none => simp [hs'] at hu'
                | some s' =>
                    simp only [hs', List.mem_map, Prod.mk.injEq] at hu'
                    obtain ⟨⟨q', kq'⟩, hq'm, hu_eq, rfl⟩ := hu'
                    have hpp' : p = p' := by
                      have h1 : (p ++ q).take L = p := by rw [← hpL, List.take_left]
                      have h2 : u.take L = p' := by rw [← hu_eq, ← hp'L, List.take_left]
                      have h3 : u.take L = (p ++ q).take L := by
                        obtain ⟨w, rfl⟩ := hu
                        rw [List.take_append_of_le_length (by rw [List.length_append, hpL]; omega)]
                      rw [← h1, ← h3, h2]
                    subst hpp'
                    rw [hs] at hs'; cases hs'
                    have hqq' : q <+: q' := by
                      obtain ⟨w, hw⟩ := hu
                      rw [← hu_eq, List.append_assoc] at hw
                      exact ⟨w, List.append_cancel_left hw⟩
                    exact hlast hkl q' hqq' hq'm
            · intro kind' h'
              rw [layoutT0_unfold hL t, if_pos hreg] at h'
              simp only [List.mem_cons, Prod.mk.injEq, List.mem_flatMap] at h'
              rcases h' with ⟨hnil, _⟩ | ⟨p', hp', h'⟩
              · have := congrArg List.length hnil; rw [List.length_append, hpL] at this; simp at this; omega
              · have hp'L : p'.length = L := (mem_pathsLen L p').1 hp'
                cases hs' : t.sub p' with
                | none => simp [hs'] at h'
                | some s' =>
                    simp only [hs', List.mem_map, Prod.mk.injEq] at h'
                    obtain ⟨⟨q', kq'⟩, hq'm, heq, rfl⟩ := h'
                    have hpp' : p = p' := by
                      have h1 : (p ++ q).take L = p := by rw [← hpL, List.take_left]
                      have h2 : (p' ++ q').take L = p' := by rw [← hp'L, List.take_left]
                      rw [← h1, ← heq, h2]
                    subst hpp'
                    rw [hs] at hs'; cases hs'
                    have hqq' : q' = q := List.append_cancel_left heq
                    subst hqq'
                    exact huniq kq' hq'm
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      refine ⟨dvd_zero L, ⟨t, sub_nil t, by simp [hreg]⟩, fun j hj => by simp at hj,
        fun _ u _ hu => ?_, fun kind' h' => ?_⟩
      · rw [layoutT0_unfold hL t, if_neg hreg] at hu; simp at hu
      · rw [layoutT0_unfold hL t, if_neg hreg] at h'; simp at h'; exact h'

private lemma layoutT0_shell_child {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (m : ℕ) (t : PTree n), t.mx ≤ m →
      ∀ (v s : Pos n), (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b t → s.length = L →
        ∃ (sv : PTree n) (kind : PieceKind),
          t.sub (v ++ s) = some sv ∧ (kind = .regular ∨ kind = .last) ∧
          (v ++ s, kind) ∈ SC.Phi.Layout2.layoutT0 L b t := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t hm v s hv hsL
    rw [layoutT0_unfold hL t] at hv
    split_ifs at hv with hreg
    · simp only [List.mem_cons, Prod.mk.injEq, List.mem_flatMap] at hv
      rcases hv with ⟨rfl, _⟩ | ⟨p, hp, hp_mem⟩
      · obtain ⟨sv, hsv, _⟩ := sub_of_le_mn (t := t) s (by omega)
        refine ⟨sv, if L + b + 2 ≤ sv.mn then .regular else .last, by simpa using hsv,
          by split_ifs <;> simp, ?_⟩
        rw [List.nil_append, layoutT0_unfold hL t, if_pos hreg, List.mem_cons]
        right
        refine List.mem_flatMap.mpr ⟨s, (mem_pathsLen L s).2 hsL, ?_⟩
        rw [hsv]
        refine List.mem_map.mpr ⟨([], if L + b + 2 ≤ sv.mn then .regular else .last), ?_, by simp⟩
        rw [layoutT0_unfold hL sv]
        split_ifs <;> simp
      · have hpL : p.length = L := (mem_pathsLen L p).1 hp
        cases hsp : t.sub p with
        | none => simp [hsp] at hp_mem
        | some sp =>
            simp only [hsp, List.mem_map, Prod.mk.injEq] at hp_mem
            obtain ⟨⟨q, kq⟩, hq_mem, rfl, rfl⟩ := hp_mem
            have hsmx : sp.mx < m := by have := length_add_mx_sub_le p hsp; omega
            obtain ⟨sv, kind, hsv, hkor, hkind⟩ := ih sp.mx hsmx sp le_rfl q s hq_mem hsL
            refine ⟨sv, kind, ?_, hkor, ?_⟩
            · rw [List.append_assoc, sub_append p (q ++ s) hsp]; exact hsv
            · rw [List.append_assoc, layoutT0_unfold hL t, if_pos hreg, List.mem_cons]
              right
              refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
              rw [hsp]
              exact List.mem_map.mpr ⟨(q ++ s, kind), hkind, rfl⟩
    · simp at hv

private lemma layoutT0_prefix_mn {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) {v : Pos n}
    (hv : v ∈ regRootsT0 L b T0) {k : ℕ} (hk : k ≤ v.length) :
    ∃ s, T0.sub (v.take k) = some s ∧ b + 2 ≤ s.mn := by
  obtain ⟨hdvd, ⟨sv, hsv, hreg⟩, hanc, _, _⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl v .regular ((mem_regRootsT0_iff L b T0 v).1 hv)
  by_cases hkv : k = v.length
  · subst hkv
    rw [List.take_length]
    exact ⟨sv, hsv, by have := hreg.1 rfl; omega⟩
  · have hlt : k < v.length := lt_of_le_of_ne hk hkv
    set j := k / L
    have hjL : j * L < v.length := by
      have : j * L ≤ k := Nat.div_mul_le_self k L
      omega
    have hreg_j := hanc j hjL
    obtain ⟨_, ⟨sj, hsj, hj_mn⟩, _, _, _⟩ :=
      mem_layoutT0_props hL T0.mx T0 le_rfl (v.take (j * L)) .regular hreg_j
    have hmn_j : L + b + 2 ≤ sj.mn := hj_mn.1 rfl
    have htake_eq : v.take k = v.take (j * L) ++ (v.take k).drop (j * L) := by
      have hle : j * L ≤ k := Nat.div_mul_le_self k L
      conv_lhs => rw [← List.take_append_drop (j * L) (v.take k)]
      rw [List.take_take, min_eq_left hle]
    have hrem : ((v.take k).drop (j * L)).length ≤ L := by
      rw [List.length_drop, List.length_take, min_eq_left hk]
      have hdm := Nat.div_add_mod k L
      have hmod := Nat.mod_lt k (show 0 < L by omega)
      have : j * L + k % L = k := by dsimp [j]; rw [mul_comm]; exact hdm
      omega
    obtain ⟨s, hs, hs_mn⟩ := sub_of_le_mn (t := sj) ((v.take k).drop (j * L)) (by omega)
    exact ⟨s, by rw [htake_eq, sub_append _ _ hsj]; exact hs, by omega⟩

private lemma mem_stopSet_iff {L b : ℕ} {T0 : PTree n} {W θ : Pos n → ℝ} {v : Pos n} :
    v ∈ stopSet L b T0 W θ ↔
      v ∈ regRootsT0 L b T0 ∧ isReached L b T0 W θ v ∧ θ v ≤ W v := by
  classical
  simp [stopSet]

private lemma stoppedFn_eq_true_iff {L b : ℕ} {T0 : PTree n} {W θ : Pos n → ℝ} {v : Pos n} :
    stoppedFn L b T0 W θ v = true ↔ v ∈ stopSet L b T0 W θ := by
  classical
  simp [stoppedFn]

private lemma isRegOf_false_iff (L b : ℕ) (T0 : PTree n) (v : Pos n) :
    isRegOf L b T0 (fun _ => false) v = true ↔ v ∈ regRootsT0 L b T0 := by
  simp [isRegOf, SC.Phi.Layout2.inheritLayout, mem_regRootsT0_iff]

private lemma isRegOf_stoppedFn_iff (L b : ℕ) (T0 : PTree n) (W θ : Pos n → ℝ) (v : Pos n) :
    isRegOf L b T0 (stoppedFn L b T0 W θ) v = true ↔
      v ∈ regRootsT0 L b T0 ∧ isReached L b T0 W θ v ∧ W v < θ v := by
  classical
  simp only [isRegOf, decide_eq_true_eq, SC.Phi.Layout2.inheritLayout, List.mem_map,
    List.mem_filter, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
    decide_eq_true_eq, not_and]
  constructor
  · rintro ⟨⟨u, ku⟩, ⟨hu_lay, hno_strict⟩, hmap⟩
    by_cases hst : stoppedFn L b T0 W θ u = true
    · simp [hst] at hmap
    · simp only [hst, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hmap
      obtain ⟨huv_eq, rfl⟩ := hmap
      subst huv_eq
      have hv_reg : u ∈ regRootsT0 L b T0 := (mem_regRootsT0_iff L b T0 u).2 hu_lay
      have hv_notS : u ∉ stopSet L b T0 W θ := fun h => hst (stoppedFn_eq_true_iff.2 h)
      have hreach : isReached L b T0 W θ u := by
        refine ⟨hv_reg, fun p hp hpu hne => ?_⟩
        by_contra hge
        have hge' : θ p ≤ W p := le_of_not_gt hge
        have hex : ∃ k : ℕ, ∃ w ∈ regRootsT0 L b T0, w.length = k ∧ w <+: u ∧ w ≠ u ∧ θ w ≤ W w :=
          ⟨p.length, p, hp, rfl, hpu, hne, hge'⟩
        let k0 := Nat.find hex
        obtain ⟨w, hw_reg, hw_len, hwu, hwne, hwge⟩ := Nat.find_spec hex
        have hw_reach : isReached L b T0 W θ w := by
          refine ⟨hw_reg, fun w' hw'_reg hw'w hw'ne => ?_⟩
          by_contra hw'ge
          have hw'ge' : θ w' ≤ W w' := le_of_not_gt hw'ge
          have hlt : w'.length < k0 := by
            have := hw'w.length_le
            have hne_len : w'.length ≠ w.length := fun h => hw'ne (hw'w.eq_of_length h)
            omega
          exact Nat.find_min hex hlt ⟨w', hw'_reg, rfl, hw'w.trans hwu,
            fun h => by subst h; have := hwu.length_le; omega, hw'ge'⟩
        have hwS : w ∈ stopSet L b T0 W θ := mem_stopSet_iff.2 ⟨hw_reg, hw_reach, hwge⟩
        have hst_w : stoppedFn L b T0 W θ w = true := stoppedFn_eq_true_iff.2 hwS
        exact hno_strict (w, .regular) ((mem_regRootsT0_iff L b T0 w).1 hw_reg) ⟨hst_w, hwu⟩ hwne
      have hlt : W u < θ u := by
        by_contra hge
        exact hv_notS (mem_stopSet_iff.2 ⟨hv_reg, hreach, le_of_not_gt hge⟩)
      exact ⟨hv_reg, hreach, hlt⟩
  · rintro ⟨hv_reg, hreach, hlt⟩
    refine ⟨(v, .regular), ⟨(mem_regRootsT0_iff L b T0 v).1 hv_reg, ?_⟩, ?_⟩
    · intro ⟨r, kr⟩ _ ⟨hst_r, hrv⟩ hrne
      have hrS : r ∈ stopSet L b T0 W θ := stoppedFn_eq_true_iff.1 hst_r
      obtain ⟨hr_reg, _, hr_ge⟩ := mem_stopSet_iff.1 hrS
      have hr_lt : W r < θ r := hreach.2 r hr_reg hrv hrne
      linarith
    · have hv_notS : v ∉ stopSet L b T0 W θ := fun hvS => by
        linarith [(mem_stopSet_iff.1 hvS).2.2]
      have hst_f : stoppedFn L b T0 W θ v = false := by
        cases h : stoppedFn L b T0 W θ v
        · rfl
        · exact absurd (stoppedFn_eq_true_iff.1 h) hv_notS
      simp [hst_f]

private lemma isRegOf_stopped_imp_false (L b : ℕ) (T0 : PTree n) (W θ : Pos n → ℝ) (v : Pos n)
    (h : isRegOf L b T0 (stoppedFn L b T0 W θ) v = true) :
    isRegOf L b T0 (fun _ => false) v = true := by
  rw [isRegOf_false_iff]
  exact ((isRegOf_stoppedFn_iff L b T0 W θ v).1 h).1

private lemma stopOK_of_isReg_nil {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) (W θ : Pos n → ℝ)
    (h0 : isRegOf L b T0 (stoppedFn L b T0 W θ) [] = true) :
    StopOK L b T0 (stoppedFn L b T0 W θ) := by
  intro r hr
  have hrS : r ∈ stopSet L b T0 W θ := stoppedFn_eq_true_iff.1 hr
  obtain ⟨hr_reg, _, hr_ge⟩ := mem_stopSet_iff.1 hrS
  have hr_lay : (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 :=
    (mem_regRootsT0_iff L b T0 r).1 hr_reg
  refine ⟨?_, hr_lay⟩
  have hr_ne : r ≠ [] := by
    rintro rfl
    have hlt := ((isRegOf_stoppedFn_iff L b T0 W θ []).1 h0).2.2
    linarith
  obtain ⟨⟨k, hk⟩, _, _, _, _⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl r .regular hr_lay
  cases k with
  | zero => simp at hk; exact absurd hk hr_ne
  | succ k' => rw [hk]; nlinarith

private lemma isReached_shell_child {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} {W θ : Pos n → ℝ}
    {v s : Pos n} (hv : isRegOf L b T0 (stoppedFn L b T0 W θ) v = true) (hsL : s.length = L)
    (hu_reg : v ++ s ∈ regRootsT0 L b T0) :
    isReached L b T0 W θ (v ++ s) := by
  obtain ⟨hv_reg, hv_reach, hv_lt⟩ := (isRegOf_stoppedFn_iff L b T0 W θ v).1 hv
  refine ⟨hu_reg, fun u hu_reg' huvs hne => ?_⟩
  obtain ⟨⟨ku, hku⟩, _, _, _, _⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl u .regular ((mem_regRootsT0_iff L b T0 u).1 hu_reg')
  obtain ⟨⟨kv, hkv⟩, _, _, _, _⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl v .regular ((mem_regRootsT0_iff L b T0 v).1 hv_reg)
  have hlen_lt : u.length < (v ++ s).length :=
    lt_of_le_of_ne huvs.length_le (fun h => hne (huvs.eq_of_length h))
  rw [List.length_append, hsL, hkv, hku] at hlen_lt
  have hku_le : ku ≤ kv := by nlinarith
  have huv : u <+: v := by
    have h1 : u = (v ++ s).take u.length := (prefix_take_eq huvs).symm
    rw [h1, List.take_append_of_le_length (by rw [hku, hkv]; exact Nat.mul_le_mul_left L hku_le)]
    exact List.take_prefix _ _
  by_cases heq : u = v
  · subst heq; exact hv_lt
  · exact hv_reach.2 u hu_reg' huv heq

private lemma no_strict_stop_of_isReg {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} {W θ : Pos n → ℝ}
    {v : Pos n} (hv : isRegOf L b T0 (stoppedFn L b T0 W θ) v = true) :
    ∀ u, u <+: v → stoppedFn L b T0 W θ u = false := by
  obtain ⟨_, hv_reach, hv_lt⟩ := (isRegOf_stoppedFn_iff L b T0 W θ v).1 hv
  intro u huv
  by_contra hst
  have hst' : stoppedFn L b T0 W θ u = true := by cases h' : stoppedFn L b T0 W θ u <;> simp_all
  obtain ⟨hu_reg, _, hu_ge⟩ := mem_stopSet_iff.1 (stoppedFn_eq_true_iff.1 hst')
  by_cases heq : u = v
  · subst heq; linarith
  · linarith [hv_reach.2 u hu_reg huv heq]

private lemma stoppedFn_eq_false_of_lt_shell {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n}
    {W θ : Pos n → ℝ} {v : Pos n} (hv : isRegOf L b T0 (stoppedFn L b T0 W θ) v = true) :
    ∀ δ : Pos n, δ.length < L → stoppedFn L b T0 W θ (v ++ δ) = false := by
  intro δ hδ
  by_cases h0 : δ = []
  · subst h0; simpa using no_strict_stop_of_isReg hL hv v List.prefix_rfl
  · by_contra hst
    have hst' : stoppedFn L b T0 W θ (v ++ δ) = true := by
      cases h' : stoppedFn L b T0 W θ (v ++ δ) <;> simp_all
    have hreg : v ++ δ ∈ regRootsT0 L b T0 := (mem_stopSet_iff.1 (stoppedFn_eq_true_iff.1 hst')).1
    obtain ⟨hdvd1, _, _, _, _⟩ :=
      mem_layoutT0_props hL T0.mx T0 le_rfl (v ++ δ) .regular ((mem_regRootsT0_iff L b T0 _).1 hreg)
    obtain ⟨hdvd2, _, _, _, _⟩ :=
      mem_layoutT0_props hL T0.mx T0 le_rfl v .regular
        ((mem_regRootsT0_iff L b T0 _).1 ((isRegOf_stoppedFn_iff L b T0 W θ v).1 hv).1)
    rw [List.length_append] at hdvd1
    have hdvdδ : L ∣ δ.length := (Nat.dvd_add_right hdvd2).mp hdvd1
    have hδpos : 0 < δ.length := List.length_pos_of_ne_nil h0
    have := Nat.le_of_dvd hδpos hdvdδ
    omega

private lemma shortAt_prefix_mn_of_isReg {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} {W θ : Pos n → ℝ} {v : Pos n}
    (hv : isRegOf L b T0 (stoppedFn L b T0 W θ) v = true) :
    let stopped := stoppedFn L b T0 W θ
    (∀ k ≤ v.length, ∃ s, (shortAt b T0 stopped).sub (v.take k) = some s ∧ b + 1 ≤ s.mn) ∧
    (∃ sv', (shortAt b T0 stopped).sub v = some sv' ∧ L + b + 1 ≤ sv'.mn) := by
  intro stopped
  have hv_reg : v ∈ regRootsT0 L b T0 := ((isRegOf_stoppedFn_iff L b T0 W θ v).1 hv).1
  obtain ⟨hdvd, ⟨sv, hsv, hsv_mn⟩, hanc, _, _⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl v .regular ((mem_regRootsT0_iff L b T0 v).1 hv_reg)
  have hstop_mn : ∀ δ s, T0.sub δ = some s → stopped δ = true → b + 1 ≤ s.mn := by
    intro δ s hs hst
    have hreg := (mem_stopSet_iff.1 (stoppedFn_eq_true_iff.1 hst)).1
    obtain ⟨_, ⟨s', hs', hmn'⟩, _, _, _⟩ :=
      mem_layoutT0_props hL T0.mx T0 le_rfl δ .regular ((mem_regRootsT0_iff L b T0 δ).1 hreg)
    rw [hs] at hs'; cases hs'
    have := hmn'.1 rfl; omega
  have hsub_v : (shortAt b T0 stopped).sub v = some (shortAt b sv (fun δ => stopped (v ++ δ))) :=
    sub_shortAt_of_no_strict_stop b v T0 stopped sv hsv (fun k hk =>
      no_strict_stop_of_isReg hL hv (v.take k) (List.take_prefix k v))
  have hshort_v : Short b L sv (shortAt b sv (fun δ => stopped (v ++ δ))) :=
    short_shortAt b L sv _ (stoppedFn_eq_false_of_lt_shell hL hv)
      (fun δ s hs hst => hstop_mn (v ++ δ) s (by rw [sub_append v δ hsv]; exact hs) hst)
  have hmn_v : L + b + 1 ≤ (shortAt b sv (fun δ => stopped (v ++ δ))).mn := by
    have := mn_short hshort_v
    have := hsv_mn.1 rfl
    omega
  refine ⟨fun k hk => ?_, _, hsub_v, hmn_v⟩
  by_cases hkv : k = v.length
  · subst hkv; rw [List.take_length]; exact ⟨_, hsub_v, by omega⟩
  · have hlt : k < v.length := lt_of_le_of_ne hk hkv
    set j := k / L
    have hj_le : j * L ≤ k := Nat.div_mul_le_self k L
    have hjL : j * L < v.length := lt_of_le_of_lt hj_le hlt
    have hreg_j := hanc j hjL
    have hj_isReg : isRegOf L b T0 stopped (v.take (j * L)) = true := by
      rw [isRegOf_stoppedFn_iff]
      obtain ⟨_, hv_reach, _⟩ := (isRegOf_stoppedFn_iff L b T0 W θ v).1 hv
      have hpre : v.take (j * L) <+: v := List.take_prefix _ _
      have hne : v.take (j * L) ≠ v := by
        intro h; have := congrArg List.length h; rw [List.length_take, min_eq_left hjL.le] at this; omega
      refine ⟨(mem_regRootsT0_iff L b T0 _).2 hreg_j,
        ⟨(mem_regRootsT0_iff L b T0 _).2 hreg_j, fun u hu huv hune =>
          hv_reach.2 u hu (huv.trans hpre) (fun h => by subst h; have := hpre.length_le; have := huv.length_le; exact hune (huv.eq_of_length (by omega)))⟩,
        hv_reach.2 _ ((mem_regRootsT0_iff L b T0 _).2 hreg_j) hpre hne⟩
    obtain ⟨_, ⟨sj, hsj, hsj_mn⟩, _, _, _⟩ :=
      mem_layoutT0_props hL T0.mx T0 le_rfl (v.take (j * L)) .regular hreg_j
    have hsub_j : (shortAt b T0 stopped).sub (v.take (j * L)) =
        some (shortAt b sj (fun δ => stopped (v.take (j * L) ++ δ))) :=
      sub_shortAt_of_no_strict_stop b _ T0 stopped sj hsj (fun m hm =>
        no_strict_stop_of_isReg hL hj_isReg _ (List.take_prefix m _))
    have hmn_j : L + b + 1 ≤ (shortAt b sj (fun δ => stopped (v.take (j * L) ++ δ))).mn := by
      have hsh : Short b L sj (shortAt b sj (fun δ => stopped (v.take (j * L) ++ δ))) :=
        short_shortAt b L sj (fun δ => stopped (v.take (j * L) ++ δ))
          (stoppedFn_eq_false_of_lt_shell hL hj_isReg)
          (fun δ s hs hst => hstop_mn _ s (by rw [sub_append _ δ hsj]; exact hs) hst)
      have := mn_short hsh; have := hsj_mn.1 rfl; omega
    have htake_eq : v.take k = v.take (j * L) ++ (v.take k).drop (j * L) := by
      conv_lhs => rw [← List.take_append_drop (j * L) (v.take k)]
      rw [List.take_take, min_eq_left hj_le]
    have hrem : ((v.take k).drop (j * L)).length ≤ L := by
      rw [List.length_drop, List.length_take, min_eq_left hk]
      have hdm := Nat.div_add_mod k L
      have hmod := Nat.mod_lt k (show 0 < L by omega)
      have : j * L + k % L = k := by dsimp [j]; rw [mul_comm]; exact hdm
      omega
    obtain ⟨s, hs, hms⟩ := sub_of_le_mn
      (t := shortAt b sj (fun δ => stopped (v.take (j * L) ++ δ)))
      ((v.take k).drop (j * L)) (by omega)
    exact ⟨s, by rw [htake_eq, sub_append _ _ hsub_j]; exact hs, by omega⟩

private lemma shell_prefix_mn_of_isReg {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} {W θ : Pos n → ℝ} {v s : Pos n}
    (hv : isRegOf L b T0 (stoppedFn L b T0 W θ) v = true) (hsL : s.length = L) :
    let stopped := stoppedFn L b T0 W θ
    (∀ k ≤ (v ++ s).length, ∃ w, (shortAt b T0 stopped).sub ((v ++ s).take k) = some w ∧ b + 1 ≤ w.mn) ∧
    (∀ k ≤ (v ++ s).length, ∃ w, T0.sub ((v ++ s).take k) = some w ∧ b + 2 ≤ w.mn) := by
  intro stopped
  obtain ⟨hsh_pre, sv', hsv', hmn_sv'⟩ := shortAt_prefix_mn_of_isReg hL hb hv
  have hv_reg := ((isRegOf_stoppedFn_iff L b T0 W θ v).1 hv).1
  obtain ⟨_, ⟨sv, hsv, hmn_sv⟩, _, _, _⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl v .regular ((mem_regRootsT0_iff L b T0 v).1 hv_reg)
  constructor
  · intro k hk
    by_cases hkv : k ≤ v.length
    · rw [List.take_append_of_le_length hkv]; exact hsh_pre k hkv
    · have htake : (v ++ s).take k = v ++ s.take (k - v.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      have hlen : (s.take (k - v.length)).length ≤ L := by rw [List.length_take]; omega
      obtain ⟨w, hw, hmw⟩ := sub_of_le_mn (t := sv') (s.take (k - v.length)) (by omega)
      exact ⟨w, by rw [htake, sub_append v _ hsv']; exact hw, by omega⟩
  · intro k hk
    by_cases hkv : k ≤ v.length
    · rw [List.take_append_of_le_length hkv]; exact layoutT0_prefix_mn hL T0 hv_reg hkv
    · have htake : (v ++ s).take k = v ++ s.take (k - v.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      have hlen : (s.take (k - v.length)).length ≤ L := by rw [List.length_take]; omega
      have hmn := hmn_sv.1 rfl
      obtain ⟨w, hw, hmw⟩ := sub_of_le_mn (t := sv) (s.take (k - v.length)) (by omega)
      exact ⟨w, by rw [htake, sub_append v _ hsv]; exact hw, by omega⟩

/-! ### `(Z3)` stopped-root sum bound `≤ 2` (self-contained) -/

private lemma stopSet_antichain {L b : ℕ} {T0 : PTree n} {W θ : Pos n → ℝ}
    {y₁ y₂ : Pos n} (h1 : y₁ ∈ stopSet L b T0 W θ) (h2 : y₂ ∈ stopSet L b T0 W θ)
    (hne : y₁ ≠ y₂) : ¬ (y₁ <+: y₂) := by
  intro hpre
  obtain ⟨h1_reg, _, h1_ge⟩ := mem_stopSet_iff.1 h1
  have h2_reach := (mem_stopSet_iff.1 h2).2.1
  linarith [h2_reach.2 y₁ h1_reg hpre hne]

private lemma stopSet_sum_le_two (hd : 2 ≤ n + 1) {L b : ℕ} {lam σ : ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hσlam : σ ≤ 4 * lam)
    {T0 : PTree n} {Ostar : Finset ℕ} {mult : ℕ → ℕ} {isWit : Pos n → ℕ → Prop}
    {θ : Pos n → ℝ} (hθ : ThOK θ) (hmult : MultOK Ostar mult)
    {v : Pos n} (hv_reg : v ∈ regRootsT0 L b T0) (hv_reach : isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ v) :
    let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
    let S := stopSet L b T0 W θ
    ∑ y ∈ S.filter (fun y => v <+: y),
      dpow n ((1 - σ / 4) * ((y.length - v.length : ℕ) : ℝ)) ≤ 2 := by
  classical
  intro W S
  by_cases hvS : v ∈ S
  · have hfilt : S.filter (fun y => v <+: y) = {v} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hyS, hvy⟩
        by_contra hne
        exact stopSet_antichain hvS hyS (Ne.symm hne) hvy
      · rintro rfl; exact ⟨hvS, List.prefix_rfl⟩
    rw [hfilt, Finset.sum_singleton, Nat.sub_self, Nat.cast_zero, mul_zero, dpow_zero]
    norm_num
  · have hWv_lt : W v < θ v := by
      by_contra hge
      exact hvS (mem_stopSet_iff.2 ⟨hv_reg, hv_reach, le_of_not_gt hge⟩)
    have hWv_le : W v ≤ 1 := le_trans hWv_lt.le (hθ v).2
    have hmono : ∑ y ∈ S.filter (fun y => v <+: y),
        dpow n ((1 - σ / 4) * ((y.length - v.length : ℕ) : ℝ)) ≤
        ∑ y ∈ S.filter (fun y => v <+: y),
          dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun y _ => dpow_antitone hd ?_
      have h1 : 1 - lam ≤ 1 - σ / 4 := by linarith
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    have hdisj : Set.PairwiseDisjoint (↑(S.filter (fun y => v <+: y)) : Set (Pos n))
        (fun y => subPos T0 y) := by
      intro y₁ hy₁ y₂ hy₂ hne
      change Disjoint (subPos T0 y₁) (subPos T0 y₂)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hp1 : y₁ <+: w := (Finset.mem_filter.mp hw₁).2
      have hp2 : y₂ <+: w := (Finset.mem_filter.mp hw₂).2
      have hS1 : y₁ ∈ S := (Finset.mem_filter.mp hy₁).1
      have hS2 : y₂ ∈ S := (Finset.mem_filter.mp hy₂).1
      rcases le_total y₁.length y₂.length with hle | hle
      · have : y₁ <+: y₂ := by
          rw [← prefix_take_eq hp1, ← prefix_take_eq hp2]
          have h := List.take_take (l := w) (i := y₁.length) (j := y₂.length)
          rw [min_eq_left hle] at h
          rw [← h]; exact List.take_prefix _ _
        exact stopSet_antichain hS1 hS2 hne this
      · have : y₂ <+: y₁ := by
          rw [← prefix_take_eq hp1, ← prefix_take_eq hp2]
          have h := List.take_take (l := w) (i := y₂.length) (j := y₁.length)
          rw [min_eq_left hle] at h
          rw [← h]; exact List.take_prefix _ _
        exact stopSet_antichain hS2 hS1 hne.symm this
    let f : Pos n → ℝ := fun w =>
      ∑ o ∈ Ostar, if isWit w o then
        (mult o : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((w.length - v.length : ℕ) : ℝ))
      else 0
    have hf_nonneg : ∀ w, 0 ≤ f w := fun w => Finset.sum_nonneg fun o _ => by
      split_ifs <;> positivity
    have hterm : ∀ y ∈ S.filter (fun y => v <+: y),
        dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) ≤
          2 * (((n + 1 : ℕ) : ℝ) ^ (3 * Blast L b + 3) * ∑ w ∈ subPos T0 y, f w) := by
      intro y hy
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
      have hvy : v <+: y := (Finset.mem_filter.mp hy).2
      have h12 : (1 / 2 : ℝ) ≤ W y := le_trans (hθ y).1 (mem_stopSet_iff.1 hyS).2.2
      have hdp0 : 0 ≤ dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) := dpow_nonneg n _
      have hmul : dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) ≤
          2 * (dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) * W y) := by nlinarith
      refine hmul.trans (le_of_eq ?_)
      congr 1
      dsimp [W, z1W]
      rw [← mul_assoc, mul_comm (dpow n _), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      have hyw : y <+: w := (Finset.mem_filter.mp hw).2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      split_ifs
      · have hlen : (y.length - v.length : ℕ) + (w.length - y.length : ℕ) = w.length - v.length := by
          have := hvy.length_le; have := hyw.length_le; omega
        have hdpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        unfold dpow
        calc ((n + 1 : ℕ) : ℝ) ^ (-((1 - lam) * ((y.length - v.length : ℕ) : ℝ))) *
              ((mult o : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((w.length - y.length : ℕ) : ℝ)))
            = (mult o : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (-((1 - lam) * ((y.length - v.length : ℕ) : ℝ))) *
                ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((w.length - y.length : ℕ) : ℝ))) := by ring
          _ = (mult o : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((w.length - v.length : ℕ) : ℝ)) := by
                rw [← Real.rpow_add hdpos]
                congr 2
                have hcast : ((y.length - v.length : ℕ) : ℝ) + ((w.length - y.length : ℕ) : ℝ) =
                    ((w.length - v.length : ℕ) : ℝ) := by exact_mod_cast hlen
                rw [← hcast]; ring
      · ring
    have hsub : (S.filter (fun y => v <+: y)).biUnion (fun y => subPos T0 y) ⊆ subPos T0 v := by
      intro w hw
      obtain ⟨y, hy, hwy⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwy).1,
        (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hwy).2⟩
    have hsum_le : ∑ y ∈ S.filter (fun y => v <+: y),
        dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ)) ≤ 2 * W v := by
      calc ∑ y ∈ S.filter (fun y => v <+: y),
            dpow n ((1 - lam) * ((y.length - v.length : ℕ) : ℝ))
          ≤ ∑ y ∈ S.filter (fun y => v <+: y),
              2 * (((n + 1 : ℕ) : ℝ) ^ (3 * Blast L b + 3) * ∑ w ∈ subPos T0 y, f w) :=
              Finset.sum_le_sum hterm
        _ = 2 * (((n + 1 : ℕ) : ℝ) ^ (3 * Blast L b + 3) *
              ∑ y ∈ S.filter (fun y => v <+: y), ∑ w ∈ subPos T0 y, f w) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = 2 * (((n + 1 : ℕ) : ℝ) ^ (3 * Blast L b + 3) *
              ∑ w ∈ (S.filter (fun y => v <+: y)).biUnion (fun y => subPos T0 y), f w) := by
              rw [Finset.sum_biUnion hdisj]
        _ ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ (3 * Blast L b + 3) * ∑ w ∈ subPos T0 v, f w) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => hf_nonneg w)
        _ = 2 * W v := rfl
    linarith

/-! ### Universal finite-domain bound on `lastC` for trees of height `≤ H` -/

section LastCBound

open Classical in
private noncomputable def treesLe (n : ℕ) : ℕ → Finset (PTree n)
  | 0 => {PTree.leaf}
  | H + 1 => insert PTree.leaf
      ((Finset.univ : Finset (Fin (n + 1) → ↥(treesLe n H))).image
        fun c => PTree.node (fun i => (c i).1))

private lemma mem_treesLe_iff (n : ℕ) :
    ∀ (H : ℕ) (s : PTree n), s ∈ treesLe n H ↔ s.mx ≤ H
  | 0, .leaf => by simp [treesLe]
  | 0, .node c => by
      simp only [treesLe, Finset.mem_singleton, reduceCtorEq, false_iff, not_le]
      have := mn_le_mx (node c); have := one_le_mn_node c; omega
  | H + 1, .leaf => by simp [treesLe]
  | H + 1, .node c => by
      simp only [treesLe, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f, hf⟩
        have hc : ∀ i, c i = (f i).1 := fun i => by
          have := congrArg (fun t => match t with | .leaf => PTree.leaf | .node g => g i) hf
          simpa using this.symm
        have h1 : (node c).mx ≤ 1 + H :=
          mx_node_le (c := c) (k := H) fun i => by rw [hc i]; exact (mem_treesLe_iff n H _).1 (f i).2
        omega
      · intro hmx
        have hi : ∀ i, c i ∈ treesLe n H := fun i =>
          (mem_treesLe_iff n H (c i)).2 (by have := mx_node_ge c i; omega)
        exact ⟨fun i => ⟨c i, hi i⟩, rfl⟩

open Classical in
private noncomputable def restrictSpin (s : PTree n) (τ : ↥(allPos s) → Bool) (γ : Pos n) : Bool :=
  if h : γ ∈ allPos s then τ ⟨γ, h⟩ else false

private lemma poisC_congr {S₁ S₂ : Finset (Pos n)} (hS : S₁ = S₂)
    (W₁ : SCAn.Poisson.hcΩ (tG n) S₁ → ℝ) (W₂ : SCAn.Poisson.hcΩ (tG n) S₂ → ℝ)
    (hW : ∀ (I : Finset (Pos n)) (h1 : I ∈ CritFPTAS.indepSets (tG n) S₁)
      (h2 : I ∈ CritFPTAS.indepSets (tG n) S₂), W₁ ⟨I, h1⟩ = W₂ ⟨I, h2⟩)
    (I : Finset (Pos n)) (z : Pos n) :
    poisC W₁ I z = poisC W₂ I z := by
  subst hS
  congr 1; funext ⟨I', hI'⟩; exact hW I' hI' hI'

private lemma lastC_congr_on_allPos (s : PTree n) (σ₁ σ₂ : Pos n → Bool)
    (h : ∀ γ ∈ allPos s, σ₁ γ = σ₂ γ) (z : Pos n) :
    lastC s σ₁ z = lastC s σ₂ z := by
  have hfree : lastFree s σ₁ = lastFree s σ₂ := by
    unfold lastFree
    congr 1; funext γ; apply propext
    refine forall_congr' fun i => not_congr (and_congr_right fun hlf => ?_)
    rw [h (γ ++ [i]) (Finset.mem_union_right _ hlf)]
  have hW : ∀ I : Finset (Pos n), lastW s σ₁ I = lastW s σ₂ I := by
    intro I
    unfold lastW
    have hval : Bridge.val s (sp σ₁) = Bridge.val s (sp σ₂) :=
      val_congr_on_leaves s _ _ fun e he => by
        simp [sp, h e (Finset.mem_union_right _ he)]
    have hsp : lastSpin s σ₁ I [] = lastSpin s σ₂ I [] := by
      unfold lastSpin
      split_ifs with h0
      · exact h [] (Finset.mem_union_right _ h0)
      · rfl
    rw [hval, hsp]
  have hocc : (nodes s).filter (fun γ => σ₁ γ = true) = (nodes s).filter (fun γ => σ₂ γ = true) :=
    Finset.filter_congr fun γ hγ => by rw [h γ (Finset.mem_union_left _ hγ)]
  unfold lastC
  rw [hocc]
  exact poisC_congr hfree _ _ (fun I _ _ => hW I) _ z

private lemma lastC_bdd_tree (s : PTree n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (σ : Pos n → Bool) (γ : Pos n), γ ∈ nodes s → |lastC s σ γ| ≤ M := by
  classical
  let g : (↥(allPos s) → Bool) × ↥(nodes s) → ℝ := fun p => |lastC s (restrictSpin s p.1) p.2.1|
  have hfin : (Set.range g).Finite := Set.finite_range g
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨max B 0, le_max_right _ _, fun σ γ hγ => ?_⟩
  let τ : ↥(allPos s) → Bool := fun p => σ p.1
  have heq : lastC s σ γ = lastC s (restrictSpin s τ) γ :=
    lastC_congr_on_allPos s σ (restrictSpin s τ) (fun p hp => by simp [restrictSpin, hp, τ]) γ
  rw [heq]
  exact (hB ⟨(τ, ⟨γ, hγ⟩), rfl⟩).trans (le_max_left _ _)

private lemma lastC_bdd (n H : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : PTree n, s.mx ≤ H → ∀ (σ : Pos n → Bool) (γ : Pos n),
      γ ∈ nodes s → |lastC s σ γ| ≤ M := by
  classical
  let Ms : PTree n → ℝ := fun s => Classical.choose (lastC_bdd_tree s)
  have hMs0 : ∀ s : PTree n, 0 ≤ Ms s := fun s => (Classical.choose_spec (lastC_bdd_tree s)).1
  have hMs : ∀ s : PTree n, ∀ σ γ, γ ∈ nodes s → |lastC s σ γ| ≤ Ms s :=
    fun s => (Classical.choose_spec (lastC_bdd_tree s)).2
  refine ⟨∑ s ∈ treesLe n H, Ms s, Finset.sum_nonneg fun s _ => hMs0 s, fun s hs σ γ hγ => ?_⟩
  exact (hMs s σ γ hγ).trans
    (Finset.single_le_sum (fun s' _ => hMs0 s') ((mem_treesLe_iff n H s).2 hs))

end LastCBound

end TreeHelpers

/-! ## 3. Coordinatewise `fullV` Lipschitz bound and `C²` mixed-difference calculus -/

section CalcHelpers

variable {n : ℕ}

private def psiDen (n : ℕ) (q : Fin (n + 1) → ℂ) : ℂ :=
  1 + ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - q i)

private def psiCoeff (n : ℕ) (j : Fin (n + 1)) (u v : Fin (n + 1) → ℂ) : ℂ :=
  (((lamc (n + 1) : ℝ) : ℂ) * ∏ i ∈ univ.erase j, (1 - u i)) / (psiDen n u * psiDen n v)

private lemma one_sub_pN_eq_qd (n : ℕ) : 1 - pN n = qd (n + 1) := by
  unfold pN qd
  have hd0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma psiDen_neut (n : ℕ) (hd : 2 ≤ n + 1) :
    psiDen n (fun _ => ((pN n : ℝ) : ℂ)) =
      ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) := by
  unfold psiDen
  have h1 : (1 : ℂ) - ((pN n : ℝ) : ℂ) = ((qd (n + 1) : ℝ) : ℂ) := by
    rw [← one_sub_pN_eq_qd n]; push_cast; rfl
  simp only [h1, prod_const, card_univ, Fintype.card_fin]
  have hmul := lamc_mul_qd_pow hd
  have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hsub : ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hreal : 1 + lamc (n + 1) * qd (n + 1) ^ (n + 1) =
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) := by rw [hmul]; field_simp; ring
  exact_mod_cast hreal

private lemma psiDen_neut_ne_zero (n : ℕ) (hd : 2 ≤ n + 1) :
    psiDen n (fun _ => ((pN n : ℝ) : ℂ)) ≠ 0 := by
  rw [psiDen_neut n hd]
  have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  exact_mod_cast hpos.ne'

private lemma psiK_neut (n : ℕ) (hd : 2 ≤ n + 1) :
    psiK (n := n) (𝕜 := ℂ) (fun _ => ((pN n : ℝ) : ℂ)) = ((pN n : ℝ) : ℂ) := by
  unfold psiK
  have h1 : (1 : ℂ) - ((pN n : ℝ) : ℂ) = ((qd (n + 1) : ℝ) : ℂ) := by
    rw [← one_sub_pN_eq_qd n]; push_cast; rfl
  simp only [h1, prod_const, card_univ, Fintype.card_fin]
  have hmul := lamc_mul_qd_pow hd
  have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hsub : ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hd0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by linarith
  have hreal : lamc (n + 1) * qd (n + 1) ^ (n + 1) /
      (1 + lamc (n + 1) * qd (n + 1) ^ (n + 1)) = pN n := by
    unfold pN; rw [hmul]; field_simp; ring
  have hcast := congrArg Complex.ofReal hreal
  push_cast at hcast; exact hcast

private lemma psiCoeff_neut (n : ℕ) (hd : 2 ≤ n + 1) (j : Fin (n + 1)) :
    psiCoeff n j (fun _ => ((pN n : ℝ) : ℂ)) (fun _ => ((pN n : ℝ) : ℂ)) =
      ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
  unfold psiCoeff
  rw [psiDen_neut n hd]
  have h1 : (1 : ℂ) - ((pN n : ℝ) : ℂ) = ((qd (n + 1) : ℝ) : ℂ) := by
    rw [← one_sub_pN_eq_qd n]; push_cast; rfl
  have hcard : (univ.erase j).card = n := by simp [card_erase_of_mem (mem_univ j)]
  simp only [h1, prod_const, hcard]
  have hmul := lamc_mul_qd_pow hd
  have hqpos : 0 < qd (n + 1) := qd_pos hd
  have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hsub : ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hd0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by linarith
  have hnum : lamc (n + 1) * qd (n + 1) ^ n =
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2 := by
    have hpow : lamc (n + 1) * qd (n + 1) ^ n * qd (n + 1) = 1 / (((n + 1 : ℕ) : ℝ) - 1) := by
      rw [mul_assoc, ← pow_succ, hmul]
    have hstep : lamc (n + 1) * qd (n + 1) ^ n = (1 / (((n + 1 : ℕ) : ℝ) - 1)) / qd (n + 1) :=
      eq_div_of_mul_eq hqpos.ne' hpow
    rw [hstep]; unfold qd; field_simp
  have hreal : (lamc (n + 1) * qd (n + 1) ^ n) /
      ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)) *
        (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1))) = 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [hnum]; field_simp
  exact_mod_cast hreal

private lemma psiK_sub_single {u v : Fin (n + 1) → ℂ} {j : Fin (n + 1)}
    (hagree : ∀ i, i ≠ j → u i = v i) (hu : psiDen n u ≠ 0) (hv : psiDen n v ≠ 0) :
    psiK (n := n) (𝕜 := ℂ) u - psiK (n := n) (𝕜 := ℂ) v = psiCoeff n j u v * (v j - u j) := by
  set A : ℂ := ((lamc (n + 1) : ℝ) : ℂ) * ∏ i ∈ univ.erase j, (1 - u i)
  have hprod_u : ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - u i) = A * (1 - u j) := by
    rw [← mul_prod_erase univ (fun i => 1 - u i) (mem_univ j)]; dsimp [A]; ring
  have herase_eq : ∏ i ∈ univ.erase j, (1 - v i) = ∏ i ∈ univ.erase j, (1 - u i) :=
    prod_congr rfl fun i hi => by rw [hagree i (ne_of_mem_erase hi)]
  have hprod_v : ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - v i) = A * (1 - v j) := by
    rw [← mul_prod_erase univ (fun i => 1 - v i) (mem_univ j), herase_eq]; dsimp [A]; ring
  unfold psiK psiCoeff
  change (((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - u i)) / psiDen n u -
      (((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - v i)) / psiDen n v =
    A / (psiDen n u * psiDen n v) * (v j - u j)
  have hdu : psiDen n u = 1 + A * (1 - u j) := by unfold psiDen; rw [hprod_u]
  have hdv : psiDen n v = 1 + A * (1 - v j) := by unfold psiDen; rw [hprod_v]
  rw [hprod_u, hprod_v]; field_simp [hu, hv]; rw [hdu, hdv]; ring

private lemma psiK_step_lip (n : ℕ) (hd : 2 ≤ n + 1) {C : ℝ}
    (hC : 1 / ((n + 1 : ℕ) : ℝ) < C) :
    ∃ δ : ℝ, 0 < δ ∧
      DifferentiableOn ℂ (psiK (n := n) (𝕜 := ℂ)) (ball (fun _ => ((pN n : ℝ) : ℂ)) δ) ∧
      ∀ u ∈ ball (fun _ => ((pN n : ℝ) : ℂ)) δ, ∀ v ∈ ball (fun _ => ((pN n : ℝ) : ℂ)) δ,
        ‖psiK (n := n) (𝕜 := ℂ) u - psiK (n := n) (𝕜 := ℂ) v‖ ≤
          C * ∑ i : Fin (n + 1), ‖u i - v i‖ := by
  let c₀ : Fin (n + 1) → ℂ := fun _ => ((pN n : ℝ) : ℂ)
  have hden_cont : Continuous (psiDen n) := by
    unfold psiDen
    exact continuous_const.add (continuous_const.mul
      (continuous_finsetProd univ fun i _ => continuous_const.sub (continuous_apply i)))
  have hden_ne : psiDen n c₀ ≠ 0 := psiDen_neut_ne_zero n hd
  have hev_den : ∀ᶠ p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) in 𝓝 (c₀, c₀),
      psiDen n p.1 ≠ 0 :=
    (hden_cont.comp continuous_fst).continuousAt.eventually_ne hden_ne
  have hev_coeff : ∀ j : Fin (n + 1),
      ∀ᶠ p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) in 𝓝 (c₀, c₀),
        ‖psiCoeff n j p.1 p.2‖ < C := by
    intro j
    have hnum_cont : ContinuousAt (fun p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) =>
        ((lamc (n + 1) : ℝ) : ℂ) * ∏ i ∈ univ.erase j, (1 - p.1 i)) (c₀, c₀) :=
      (continuous_const.mul <| continuous_finsetProd _ fun i _ =>
        continuous_const.sub ((continuous_apply i).comp continuous_fst)).continuousAt
    have hden2_cont : ContinuousAt (fun p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) =>
        psiDen n p.1 * psiDen n p.2) (c₀, c₀) :=
      ((hden_cont.comp continuous_fst).mul (hden_cont.comp continuous_snd)).continuousAt
    have hcoeff_cont : ContinuousAt (fun p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) =>
        ‖psiCoeff n j p.1 p.2‖) (c₀, c₀) :=
      (hnum_cont.div hden2_cont (mul_ne_zero hden_ne hden_ne)).norm
    have hval : ‖psiCoeff n j c₀ c₀‖ = 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [psiCoeff_neut n hd j, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hcoeff_cont.eventually (Iio_mem_nhds (by dsimp only; rwa [hval]))
  have hev_all : ∀ᶠ p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) in 𝓝 (c₀, c₀),
      psiDen n p.1 ≠ 0 ∧ ∀ j : Fin (n + 1), ‖psiCoeff n j p.1 p.2‖ < C :=
    hev_den.and (eventually_all.mpr hev_coeff)
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨δ, hδ, hball⟩ := hev_all
  have hden_ball : ∀ u ∈ ball c₀ δ, psiDen n u ≠ 0 := fun u hu =>
    (hball (y := (u, u)) (by rw [Prod.dist_eq, max_self]; exact hu)).1
  have hcoeff_ball : ∀ u ∈ ball c₀ δ, ∀ v ∈ ball c₀ δ, ∀ j : Fin (n + 1),
      ‖psiCoeff n j u v‖ ≤ C := fun u hu v hv j =>
    (hball (y := (u, v)) (by rw [Prod.dist_eq]; exact max_lt hu hv)).2 j |>.le
  refine ⟨δ, hδ, ?_, ?_⟩
  · have hprod_diff : Differentiable ℂ (fun q : Fin (n + 1) → ℂ => ∏ i : Fin (n + 1), (1 - q i)) :=
      fun q => (HasFDerivAt.finsetProd fun i _ =>
        (((differentiable_const (1 : ℂ)).fun_sub (differentiable_apply i)) q).hasFDerivAt).differentiableAt
    have hnum_diff : Differentiable ℂ (fun q : Fin (n + 1) → ℂ =>
        ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - q i)) :=
      (differentiable_const _).fun_mul hprod_diff
    have hden_diff : Differentiable ℂ (psiDen n) :=
      (differentiable_const (1 : ℂ)).fun_add hnum_diff
    have hpsi_eq : (psiK (n := n) (𝕜 := ℂ)) = fun q =>
        (((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - q i)) * (psiDen n q)⁻¹ := by
      funext q; simp [psiK, psiDen, div_eq_mul_inv]
    rw [hpsi_eq]
    exact hnum_diff.differentiableOn.fun_mul (hden_diff.differentiableOn.fun_inv hden_ball)
  · intro u hu v hv
    let hyb : ℕ → Fin (n + 1) → ℂ := fun k i => if (i : ℕ) < k then v i else u i
    have hhyb_mem : ∀ k, hyb k ∈ ball c₀ δ := fun k => by
      rw [mem_ball, dist_pi_lt_iff hδ]
      intro i; dsimp [hyb]; split_ifs
      · exact lt_of_le_of_lt (dist_le_pi_dist v c₀ i) hv
      · exact lt_of_le_of_lt (dist_le_pi_dist u c₀ i) hu
    have hhyb0 : hyb 0 = u := by funext i; simp [hyb]
    have hhybN : hyb (n + 1) = v := by funext i; simp [hyb, i.isLt]
    have htele : psiK (n := n) (𝕜 := ℂ) u - psiK (n := n) (𝕜 := ℂ) v =
        ∑ i : Fin (n + 1), (psiK (n := n) (𝕜 := ℂ) (hyb i.1) -
          psiK (n := n) (𝕜 := ℂ) (hyb (i.1 + 1))) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => psiK (n := n) (𝕜 := ℂ) (hyb k) -
        psiK (n := n) (𝕜 := ℂ) (hyb (k + 1))) (n + 1),
        sum_range_sub' (fun k => psiK (n := n) (𝕜 := ℂ) (hyb k)) (n + 1), hhyb0, hhybN]
    rw [htele, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    have hagree : ∀ i : Fin (n + 1), i ≠ j → hyb j.1 i = hyb (j.1 + 1) i := by
      intro i hij
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      have hiff : (i : ℕ) < j.1 ↔ (i : ℕ) < j.1 + 1 := by omega
      simp [hyb, hiff]
    rw [psiK_sub_single hagree (hden_ball _ (hhyb_mem j.1)) (hden_ball _ (hhyb_mem (j.1 + 1)))]
    simp only [hyb, lt_self_iff_false, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one, norm_mul,
      norm_sub_rev]
    exact mul_le_mul_of_nonneg_right
      (hcoeff_ball _ (hhyb_mem j.1) _ (hhyb_mem (j.1 + 1)) j) (norm_nonneg _)

private def shellSplit {n h : ℕ} : ShellIx n (h + 1) ≃ Fin (n + 1) × ShellIx n h where
  toFun t := match ht : t.1 with
    | [] => absurd (by simpa [ht] using t.2) (Nat.zero_ne_add_one h)
    | i :: l => (i, ⟨l, by have := t.2; simp [ht] at this; exact this⟩)
  invFun p := ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
  left_inv t := by rcases t with ⟨_ | ⟨i, l⟩, hl⟩; { simp at hl }; rfl
  right_inv p := by rcases p with ⟨i, ⟨l, hl⟩⟩; rfl

private lemma extV_cons {h : ℕ} (x : ShellIx n (h + 1) → ℂ) (i : Fin (n + 1)) :
    (fun δ => extV x (i :: δ)) = extV (fun s : ShellIx n h => x (shellSplit.symm (i, s))) := by
  funext δ; unfold extV
  by_cases hδ : δ.length = h
  · simp only [List.length_cons, hδ, ↓reduceDIte]; rfl
  · simp [hδ]

private lemma fullV_ind_lip (hd : 2 ≤ n + 1) {C δ : ℝ}
    (hC : 0 < C) (hK : 1 ≤ ((n + 1 : ℕ) : ℝ) * C) (hδ : 0 < δ)
    (hpsi_diff : DifferentiableOn ℂ (psiK (n := n) (𝕜 := ℂ)) (ball (fun _ => ((pN n : ℝ) : ℂ)) δ))
    (hpsi_lip : ∀ u ∈ ball (fun _ => ((pN n : ℝ) : ℂ)) δ,
      ∀ v ∈ ball (fun _ => ((pN n : ℝ) : ℂ)) δ,
      ‖psiK (n := n) (𝕜 := ℂ) u - psiK (n := n) (𝕜 := ℂ) v‖ ≤
        C * ∑ i : Fin (n + 1), ‖u i - v i‖) :
    ∀ h : ℕ, ∀ r : ℝ, 0 < r → (((n + 1 : ℕ) : ℝ) * C) ^ h * r ≤ δ →
      fullV (𝕜 := ℂ) h (extV (neut n h)) = ((pN n : ℝ) : ℂ) ∧
      DifferentiableOn ℂ (fun x : ShellIx n h → ℂ => fullV (𝕜 := ℂ) h (extV x))
        (ball (neut n h) r) ∧
      (∀ x ∈ ball (neut n h) r, ∀ y ∈ ball (neut n h) r,
        ‖fullV (𝕜 := ℂ) h (extV x) - fullV (𝕜 := ℂ) h (extV y)‖ ≤
          C ^ h * ∑ s : ShellIx n h, ‖x s - y s‖) := by
  intro h
  induction h with
  | zero =>
    intro r _ _
    have h0 : ∀ x : ShellIx n 0 → ℂ, fullV (𝕜 := ℂ) 0 (extV x) = x ⟨[], rfl⟩ := fun x => by
      simp [fullV, extV]
    refine ⟨by simp [h0, neut], by simp_rw [h0]; exact (differentiable_apply _).differentiableOn, ?_⟩
    intro x _ y _
    let s0 : ShellIx n 0 := ⟨[], rfl⟩
    have huniv : (univ : Finset (ShellIx n 0)) = {s0} := by
      ext s; simp only [mem_univ, mem_singleton, true_iff]
      exact Subtype.ext (List.eq_nil_of_length_eq_zero s.2)
    rw [h0, h0, huniv, sum_singleton, pow_zero, one_mul]
  | succ h ih =>
    intro r hr hKr
    have hKr' : (((n + 1 : ℕ) : ℝ) * C) ^ h * r ≤ δ := by
      have hpow : (((n + 1 : ℕ) : ℝ) * C) ^ h ≤ (((n + 1 : ℕ) : ℝ) * C) ^ (h + 1) :=
        pow_le_pow_right₀ hK (Nat.le_add_right h 1)
      nlinarith
    obtain ⟨hneut_h, hdiff_h, hlip_h⟩ := ih r hr hKr'
    let restr : Fin (n + 1) → (ShellIx n (h + 1) → ℂ) → (ShellIx n h → ℂ) :=
      fun i x s => x (shellSplit.symm (i, s))
    let G : (ShellIx n (h + 1) → ℂ) → Fin (n + 1) → ℂ :=
      fun x i => fullV (𝕜 := ℂ) h (extV (restr i x))
    have hcomp : ∀ x : ShellIx n (h + 1) → ℂ,
        fullV (𝕜 := ℂ) (h + 1) (extV x) = psiK (n := n) (𝕜 := ℂ) (G x) := fun x => by
      simp only [fullV, G, restr]; congr 1; funext i; rw [extV_cons x i]
    have hrestr_mem : ∀ i, ∀ x ∈ ball (neut n (h + 1)) r, restr i x ∈ ball (neut n h) r := by
      intro i x hx; rw [mem_ball, dist_pi_lt_iff hr]; intro s
      exact lt_of_le_of_lt (dist_le_pi_dist x (neut n (h + 1)) (shellSplit.symm (i, s))) hx
    have hG_mem : ∀ x ∈ ball (neut n (h + 1)) r, G x ∈ ball (fun _ => ((pN n : ℝ) : ℂ)) δ := by
      intro x hx; rw [mem_ball, dist_pi_lt_iff hδ]; intro i
      rw [dist_eq_norm, ← hneut_h]
      have h1 := hlip_h (restr i x) (hrestr_mem i x hx) (neut n h) (mem_ball_self hr)
      have hne : (univ : Finset (ShellIx n h)).Nonempty :=
        ⟨⟨List.replicate h ⟨0, Nat.succ_pos n⟩, List.length_replicate⟩, mem_univ _⟩
      have hlt : ∑ s : ShellIx n h, ‖restr i x s - neut n h s‖ < ∑ _s : ShellIx n h, r :=
        sum_lt_sum_of_nonempty hne fun s _ => by
          rw [← dist_eq_norm]
          exact lt_of_le_of_lt (dist_le_pi_dist _ _ s) (hrestr_mem i x hx)
      have hcard : ∑ _s : ShellIx n h, r = ((n + 1 : ℕ) : ℝ) ^ h * r := by simp [ShellIx]
      calc ‖G x i - fullV (𝕜 := ℂ) h (extV (neut n h))‖
          ≤ C ^ h * ∑ s : ShellIx n h, ‖restr i x s - neut n h s‖ := h1
        _ < C ^ h * (((n + 1 : ℕ) : ℝ) ^ h * r) := by
            rw [← hcard]; exact mul_lt_mul_of_pos_left hlt (pow_pos hC h)
        _ = (((n + 1 : ℕ) : ℝ) * C) ^ h * r := by rw [mul_pow]; ring
        _ ≤ δ := hKr'
    refine ⟨?_, ?_, ?_⟩
    · rw [hcomp]; have hGn : G (neut n (h + 1)) = fun _ => ((pN n : ℝ) : ℂ) := by funext i; exact hneut_h
      rw [hGn, psiK_neut n hd]
    · simp_rw [hcomp]
      have hG_diff : DifferentiableOn ℂ G (ball (neut n (h + 1)) r) := by
        rw [differentiableOn_pi]; intro i
        exact hdiff_h.comp (differentiable_pi.mpr fun s => differentiable_apply _).differentiableOn
          (fun x hx => hrestr_mem i x hx)
      exact hpsi_diff.comp hG_diff hG_mem
    · intro x hx y hy
      rw [hcomp x, hcomp y]
      have hsum_eq : ∑ i : Fin (n + 1), ∑ s : ShellIx n h, ‖restr i x s - restr i y s‖ =
          ∑ t : ShellIx n (h + 1), ‖x t - y t‖ := by
        rw [← Fintype.sum_prod_type']
        exact Equiv.sum_comp shellSplit.symm (fun t : ShellIx n (h + 1) => ‖x t - y t‖)
      calc ‖psiK (n := n) (𝕜 := ℂ) (G x) - psiK (n := n) (𝕜 := ℂ) (G y)‖
          ≤ C * ∑ i : Fin (n + 1), ‖G x i - G y i‖ := hpsi_lip _ (hG_mem x hx) _ (hG_mem y hy)
        _ ≤ C * ∑ i : Fin (n + 1), (C ^ h * ∑ s : ShellIx n h, ‖restr i x s - restr i y s‖) :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum fun i _ => hlip_h _ (hrestr_mem i x hx) _ (hrestr_mem i y hy)) hC.le
        _ = C ^ (h + 1) * ∑ t : ShellIx n (h + 1), ‖x t - y t‖ := by
            rw [← mul_sum, ← mul_assoc, ← pow_succ', hsum_eq]

private lemma psi_lip_near_neut (hd : 2 ≤ n + 1) (σ : ℝ) (hσ : 0 < σ) (L : ℕ)
    (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))
        (ball (neut n L) r₁) ∧
      ∀ x ∈ ball (neut n L) r₁, ∀ y ∈ ball (neut n L) r₁,
        ‖fullV (𝕜 := ℂ) L (extV x) - fullV (𝕜 := ℂ) L (extV y)‖ ≤
          dpow n ((1 - σ / 8) * (L : ℝ)) * ∑ s : ShellIx n L, ‖x s - y s‖ := by
  let C : ℝ := dpow n (1 - σ / 8)
  have hd_gt : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hC_pos : 0 < C := by dsimp [C, dpow]; positivity
  have hC_gt : 1 / ((n + 1 : ℕ) : ℝ) < C := by
    dsimp [C, dpow]; rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hd_gt (by linarith)
  have hK_ge : 1 ≤ ((n + 1 : ℕ) : ℝ) * C := by
    have := mul_lt_mul_of_pos_left hC_gt hd_pos
    rw [mul_one_div_cancel hd_pos.ne'] at this; exact this.le
  obtain ⟨δ, hδ, hpsi_diff, hpsi_lip⟩ := psiK_step_lip n hd hC_gt
  let K : ℝ := ((n + 1 : ℕ) : ℝ) * C
  have hKL_pos : 0 < K ^ L := pow_pos (by positivity) L
  let r₁ : ℝ := min r₀ (δ / K ^ L)
  have hr₁_pos : 0 < r₁ := lt_min hr₀ (div_pos hδ hKL_pos)
  have hKr₁ : K ^ L * r₁ ≤ δ := by
    calc K ^ L * r₁ ≤ K ^ L * (δ / K ^ L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hKL_pos.le
      _ = δ := mul_div_cancel₀ δ hKL_pos.ne'
  obtain ⟨_, hdiff, hlip⟩ := fullV_ind_lip hd hC_pos hK_ge hδ hpsi_diff hpsi_lip L r₁ hr₁_pos hKr₁
  have hCL : C ^ L = dpow n ((1 - σ / 8) * (L : ℝ)) := by
    dsimp [C, dpow]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; ring
  rw [hCL] at hlip
  exact ⟨r₁, hr₁_pos, min_le_left _ _, hdiff, hlip⟩

private lemma fderiv_le_of_l1_lip {L : ℕ} {F : (ShellIx n L → ℂ) → ℂ} {c : ShellIx n L → ℂ}
    {R K : ℝ} (hF : DifferentiableOn ℂ F (ball c R))
    (hlip : ∀ x ∈ ball c R, ∀ y ∈ ball c R, ‖F x - F y‖ ≤ K * ∑ s : ShellIx n L, ‖x s - y s‖)
    {u : ShellIx n L → ℂ} (hu : u ∈ ball c R) (v : ShellIx n L → ℂ) :
    ‖fderiv ℂ F u v‖ ≤ K * ∑ s : ShellIx n L, ‖v s‖ := by
  have hFu : HasFDerivAt F (fderiv ℂ F u) u :=
    (hF.differentiableAt (isOpen_ball.mem_nhds hu)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at h1
    exact h1.const_add u
  have hcomp : HasDerivAt (fun t : ℝ => F (u + t • v)) (fderiv ℂ F u v) 0 := by
    have hFu' : HasFDerivAt F (fderiv ℂ F u) (u + (0 : ℝ) • v) := by simpa using hFu
    exact (hFu'.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hline
  have htend := hcomp.tendsto_slope_zero_right
  have hnorm_tend : Tendsto (fun t : ℝ => ‖t⁻¹ • (F (u + t • v) - F u)‖)
      (𝓝[>] 0) (𝓝 ‖fderiv ℂ F u v‖) := by
    have h := htend.norm
    simpa [slope_def_module] using h
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖t⁻¹ • (F (u + t • v) - F u)‖ ≤ K * ∑ s : ShellIx n L, ‖v s‖ := by
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, u + t • v ∈ ball c R := by
      have hcont : ContinuousAt (fun t : ℝ => u + t • v) 0 := by fun_prop
      have h0 : u + (0 : ℝ) • v ∈ ball c R := by simpa using hu
      exact nhdsWithin_le_nhds (hcont.preimage_mem_nhds (isOpen_ball.mem_nhds h0))
    filter_upwards [self_mem_nhdsWithin, hmem] with t ht htu
    have htpos : (0 : ℝ) < t := ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos)]
    have h1 := hlip (u + t • v) htu u hu
    have hsum : ∑ s : ShellIx n L, ‖(u + t • v) s - u s‖ =
        t * ∑ s : ShellIx n L, ‖v s‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [abs_of_pos htpos]
    rw [hsum] at h1
    calc t⁻¹ * ‖F (u + t • v) - F u‖
        ≤ t⁻¹ * (K * (t * ∑ s : ShellIx n L, ‖v s‖)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr htpos.le)
      _ = K * ∑ s : ShellIx n L, ‖v s‖ := by field_simp [htpos.ne']
  exact le_of_tendsto hnorm_tend hev

private lemma analyticOnNhd_shell {L : ℕ} {F : (ShellIx n L → ℂ) → ℂ} {c : ShellIx n L → ℂ}
    {R : ℝ} (hF : DifferentiableOn ℂ F (ball c R)) :
    AnalyticOnNhd ℂ F (ball c R) := by
  let e : (ShellIx n L → ℂ) ≃ₗᵢ[ℂ] (Fin ((n + 1) ^ L) → ℂ) :=
    { toFun := fun x i => x ((shellEquiv n L).symm i)
      invFun := fun y s => y (shellEquiv n L s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by funext s; simp
      right_inv := fun y => by funext i; simp
      norm_map' := fun x => by
        simp only [Pi.norm_def]
        congr 1
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun i _ => ?_
          exact Finset.le_sup (f := fun s : ShellIx n L => ‖x s‖₊) (Finset.mem_univ _)
        · refine Finset.sup_le fun s _ => ?_
          have h := Finset.le_sup (f := fun i : Fin ((n + 1) ^ L) => ‖x ((shellEquiv n L).symm i)‖₊)
            (Finset.mem_univ (shellEquiv n L s))
          simpa using h }
  have hmaps_symm : Set.MapsTo e.symm (ball (e c) R) (ball c R) := fun y hy => by
    rw [mem_ball] at hy ⊢
    rw [← e.symm.isometry.dist_eq y (e c)] at hy
    simpa using hy
  have hG_diff : DifferentiableOn ℂ (F ∘ e.symm) (ball (e c) R) :=
    hF.comp e.symm.toContinuousLinearMap.differentiable.differentiableOn hmaps_symm
  have hG_an : AnalyticOnNhd ℂ (F ∘ e.symm) (ball (e c) R) :=
    SCAn.MVHol.mvhol_analyticOnNhd isOpen_ball hG_diff
  intro x hx
  have hex : e x ∈ ball (e c) R := by
    rw [mem_ball] at hx ⊢
    rwa [e.isometry.dist_eq x c]
  have hcomp : AnalyticAt ℂ ((F ∘ e.symm) ∘ e) x :=
    (hG_an (e x) hex).comp (e.toContinuousLinearMap.analyticAt x)
  have heq : (F ∘ e.symm) ∘ e = F := by funext y; simp
  rwa [heq] at hcomp

private lemma c1_diff_bound {L : ℕ} {F : (ShellIx n L → ℂ) → ℂ} {c : ShellIx n L → ℂ}
    {R M : ℝ} (hF : DifferentiableOn ℂ F (ball c R))
    (hM : ∀ u ∈ ball c R, ‖iteratedFDeriv ℂ 1 F u‖ ≤ M)
    {x y : ShellIx n L → ℂ} (hx : x ∈ ball c R) (hy : y ∈ ball c R) :
    ‖F x - F y‖ ≤ M * ‖x - y‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun u hu => hF.differentiableAt (isOpen_ball.mem_nhds hu))
    (fun u hu => by simpa [norm_iteratedFDeriv_one] using hM u hu)
    (convex_ball c R) hy hx
  simpa using h

private lemma c2_mixed_diff_bound {L : ℕ} {F : (ShellIx n L → ℂ) → ℂ} {c : ShellIx n L → ℂ}
    {R K₁ M : ℝ} (hM0 : 0 ≤ M) (hF : DifferentiableOn ℂ F (ball c R))
    (hD1 : ∀ u ∈ ball c R, ∀ v : ShellIx n L → ℂ, ‖fderiv ℂ F u v‖ ≤ K₁ * ∑ s : ShellIx n L, ‖v s‖)
    (hD2 : ∀ u ∈ ball c R, ‖iteratedFDeriv ℂ 2 F u‖ ≤ M)
    {x₁ x₀ y₁ y₀ : ShellIx n L → ℂ}
    (hx₁ : x₁ ∈ ball c R) (hx₀ : x₀ ∈ ball c R) (hy₁ : y₁ ∈ ball c R) (hy₀ : y₀ ∈ ball c R) :
    ‖(F x₁ - F y₁) - (F x₀ - F y₀)‖ ≤
      K₁ * ∑ s : ShellIx n L, ‖(x₁ s - y₁ s) - (x₀ s - y₀ s)‖ +
        M * (‖x₀ - y₀‖ + ‖x₁ - y₁‖) * ‖y₁ - y₀‖ := by
  have han : AnalyticOnNhd ℂ F (ball c R) := analyticOnNhd_shell hF
  have hDF_diff : ∀ u ∈ ball c R, DifferentiableAt ℂ (fderiv ℂ F) u :=
    fun u hu => (han.fderiv u hu).differentiableAt
  have hDF_lip : ∀ u ∈ ball c R, ∀ v ∈ ball c R, ‖fderiv ℂ F u - fderiv ℂ F v‖ ≤ M * ‖u - v‖ := by
    intro u hu v hv
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) hDF_diff (fun z hz => ?_)
      (convex_ball c R) hv hu
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hD2 z hz
  let q : ℝ → ShellIx n L → ℂ := fun t => x₀ + t • (x₁ - x₀)
  let p : ℝ → ShellIx n L → ℂ := fun t => y₀ + t • (y₁ - y₀)
  let h : ℝ → ℂ := fun t => F (q t) - F (p t)
  have hq_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, q t ∈ ball c R := by
    intro t ⟨ht0, ht1⟩
    have hq_eq : q t = (1 - t) • x₀ + t • x₁ := by
      funext s; simp [q, Complex.real_smul]; ring
    rw [hq_eq]
    exact (convex_ball c R) hx₀ hx₁ (by linarith) ht0 (by ring)
  have hp_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, p t ∈ ball c R := by
    intro t ⟨ht0, ht1⟩
    have hp_eq : p t = (1 - t) • y₀ + t • y₁ := by
      funext s; simp [p, Complex.real_smul]; ring
    rw [hp_eq]
    exact (convex_ball c R) hy₀ hy₁ (by linarith) ht0 (by ring)
  let B : ℝ := K₁ * ∑ s : ShellIx n L, ‖(x₁ s - y₁ s) - (x₀ s - y₀ s)‖ +
    M * (‖x₀ - y₀‖ + ‖x₁ - y₁‖) * ‖y₁ - y₀‖
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt h (fderiv ℂ F (q t) (x₁ - x₀) - fderiv ℂ F (p t) (y₁ - y₀))
        (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have hqd : HasDerivAt q (x₁ - x₀) t := by
      have h1 : HasDerivAt (fun s : ℝ => s • (x₁ - x₀)) ((1 : ℝ) • (x₁ - x₀)) t :=
        (hasDerivAt_id t).smul_const (x₁ - x₀)
      rw [one_smul] at h1
      exact h1.const_add x₀
    have hpd : HasDerivAt p (y₁ - y₀) t := by
      have h1 : HasDerivAt (fun s : ℝ => s • (y₁ - y₀)) ((1 : ℝ) • (y₁ - y₀)) t :=
        (hasDerivAt_id t).smul_const (y₁ - y₀)
      rw [one_smul] at h1
      exact h1.const_add y₀
    have hFq : HasFDerivAt F (fderiv ℂ F (q t)) (q t) :=
      (hF.differentiableAt (isOpen_ball.mem_nhds (hq_mem t ht))).hasFDerivAt
    have hFp : HasFDerivAt F (fderiv ℂ F (p t)) (p t) :=
      (hF.differentiableAt (isOpen_ball.mem_nhds (hp_mem t ht))).hasFDerivAt
    have hcompq : HasDerivAt (fun s : ℝ => F (q s)) (fderiv ℂ F (q t) (x₁ - x₀)) t :=
      (hFq.restrictScalars ℝ).comp_hasDerivAt t hqd
    have hcompp : HasDerivAt (fun s : ℝ => F (p s)) (fderiv ℂ F (p t) (y₁ - y₀)) t :=
      (hFp.restrictScalars ℝ).comp_hasDerivAt t hpd
    exact (hcompq.sub hcompp).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℂ F (q t) (x₁ - x₀) - fderiv ℂ F (p t) (y₁ - y₀)‖ ≤ B := by
    intro t ht
    have hdecomp : fderiv ℂ F (q t) (x₁ - x₀) - fderiv ℂ F (p t) (y₁ - y₀) =
        fderiv ℂ F (q t) ((x₁ - y₁) - (x₀ - y₀)) +
          (fderiv ℂ F (q t) - fderiv ℂ F (p t)) (y₁ - y₀) := by
      have : x₁ - x₀ = ((x₁ - y₁) - (x₀ - y₀)) + (y₁ - y₀) := by abel
      rw [this, map_add, sub_apply]; abel
    rw [hdecomp]
    have hterm1 : ‖fderiv ℂ F (q t) ((x₁ - y₁) - (x₀ - y₀))‖ ≤
        K₁ * ∑ s : ShellIx n L, ‖(x₁ s - y₁ s) - (x₀ s - y₀ s)‖ :=
      hD1 (q t) (hq_mem t ht) ((x₁ - y₁) - (x₀ - y₀))
    have hqp : ‖q t - p t‖ ≤ ‖x₀ - y₀‖ + ‖x₁ - y₁‖ := by
      have heq : q t - p t = (1 - t) • (x₀ - y₀) + t • (x₁ - y₁) := by
        funext s; simp [q, p, Complex.real_smul]; ring
      rw [heq]
      calc ‖(1 - t) • (x₀ - y₀) + t • (x₁ - y₁)‖
          ≤ ‖(1 - t) • (x₀ - y₀)‖ + ‖t • (x₁ - y₁)‖ := norm_add_le _ _
        _ = (1 - t) * ‖x₀ - y₀‖ + t * ‖x₁ - y₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
        _ ≤ 1 * ‖x₀ - y₀‖ + 1 * ‖x₁ - y₁‖ := by
            nlinarith [ht.1, ht.2, norm_nonneg (x₀ - y₀), norm_nonneg (x₁ - y₁)]
        _ = ‖x₀ - y₀‖ + ‖x₁ - y₁‖ := by ring
    have hterm2 : ‖(fderiv ℂ F (q t) - fderiv ℂ F (p t)) (y₁ - y₀)‖ ≤
        M * (‖x₀ - y₀‖ + ‖x₁ - y₁‖) * ‖y₁ - y₀‖ := by
      calc ‖(fderiv ℂ F (q t) - fderiv ℂ F (p t)) (y₁ - y₀)‖
          ≤ ‖fderiv ℂ F (q t) - fderiv ℂ F (p t)‖ * ‖y₁ - y₀‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ‖q t - p t‖) * ‖y₁ - y₀‖ :=
              mul_le_mul_of_nonneg_right (hDF_lip _ (hq_mem t ht) _ (hp_mem t ht)) (norm_nonneg _)
        _ ≤ (M * (‖x₀ - y₀‖ + ‖x₁ - y₁‖)) * ‖y₁ - y₀‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqp hM0) (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have h1 : h 1 = F x₁ - F y₁ := by simp [h, q, p]
  have h0 : h 0 = F x₀ - F y₀ := by simp [h, q, p]
  rw [h1, h0] at hmvt
  simpa using hmvt

end CalcHelpers

/-! ## 4. Shell dependence (`extV`), `z4f` recursion/invariance, and polydisc stay -/

section Z4fHelpers

variable {n : ℕ}

private lemma fullV_congr {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (h : ℕ) (t₁ t₂ : Pos n → 𝕜),
      (∀ γ, γ.length = h → t₁ γ = t₂ γ) → fullV h t₁ = fullV h t₂
  | 0, t₁, t₂, h => h [] rfl
  | h + 1, t₁, t₂, heq => by
      simp only [fullV]; congr 1; funext i
      exact fullV_congr h _ _ fun δ hδ => heq (i :: δ) (by simp [hδ])

private lemma fullV_extV_eq (L : ℕ) (g : Pos n → ℂ) :
    fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => g s.1)) = fullV (𝕜 := ℂ) L g :=
  fullV_congr L _ _ fun γ hγ => by simp [extV, hγ]

private lemma blkA_congr {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (h : ℕ) (t₁ t₂ : Pos n → 𝕜) (τ : Pos n → Bool) (s : Pos n),
      (∀ γ, γ.length = h → t₁ γ = t₂ γ) → blkA h t₁ τ s = blkA h t₂ τ s
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, [], _ => rfl
  | h + 1, t₁, t₂, τ, j :: s', heq => by
      simp only [blkA]
      have hk2 : k2F h t₁ τ j (j :: s') = k2F h t₂ τ j (j :: s') := by
        have hfull : fullV (h + 1) t₁ = fullV (h + 1) t₂ := fullV_congr (h + 1) t₁ t₂ heq
        have hsub : ∀ k : Fin (n + 1),
            fullV h (fun δ => t₁ (k :: δ)) = fullV h (fun δ => t₂ (k :: δ)) := fun k =>
          fullV_congr h _ _ fun δ hδ => heq (k :: δ) (by simp [hδ])
        have hhK : ∀ τ' k, hK h t₁ τ' k = hK h t₂ τ' k := fun τ' k => by
          unfold hK; rw [hsub k]
        unfold k2F
        rw [hfull, hsub j]
        have hp1 : ∏ k ∈ univ.filter (· < j), hK h t₁ τ k =
            ∏ k ∈ univ.filter (· < j), hK h t₂ τ k :=
          Finset.prod_congr rfl fun k _ => hhK τ k
        have hp2 : ∏ k, hK h t₁ (Function.update τ (j :: s') true) k =
            ∏ k, hK h t₂ (Function.update τ (j :: s') true) k :=
          Finset.prod_congr rfl fun k _ => hhK _ k
        rw [hp1, hp2]
      rw [hk2, blkA_congr h _ _ _ s' (fun δ hδ => heq (j :: δ) (by simp [hδ]))]

private lemma blkA_extV_eq (L : ℕ) (g : Pos n → ℂ) (τ : Pos n → Bool) (s : Pos n) :
    blkA (𝕜 := ℂ) L (extV (fun u : ShellIx n L => g u.1)) τ s = blkA (𝕜 := ℂ) L g τ s :=
  blkA_congr L _ _ τ s fun γ hγ => by simp [extV, hγ]

private lemma blkC_congr {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t₁ t₂ : Pos n → 𝕜)
    (σ : Pos n → Bool) (z : Pos n) (heq : ∀ γ, γ.length = h → t₁ γ = t₂ γ) :
    blkC h t₁ σ z = blkC h t₂ σ z := by
  unfold blkC
  have hW : (fun I : SCAn.Poisson.hcΩ (tG n) (blkFree h σ) => blkW h t₁ σ I.1) =
      (fun I : SCAn.Poisson.hcΩ (tG n) (blkFree h σ) => blkW h t₂ σ I.1) := by
    funext I; unfold blkW
    rw [fullV_congr h t₁ t₂ heq]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsL : s.length = h := (mem_leaves_full h s).1 hs
    rw [blkA_congr h t₁ t₂ σ s heq, heq s hsL]
  rw [hW]

private lemma blkC_extV_eq (L : ℕ) (g : Pos n → ℂ) (σ : Pos n → Bool) (z : Pos n) :
    blkC (𝕜 := ℂ) L (extV (fun u : ShellIx n L => g u.1)) σ z = blkC (𝕜 := ℂ) L g σ z :=
  blkC_congr L _ _ σ z fun γ hγ => by simp [extV, hγ]

private lemma psiK_real (q : Fin (n + 1) → ℝ) :
    psiK (n := n) (𝕜 := ℝ) q = SCAng.fwdV (lamc (n + 1)) q := rfl

private lemma fullV_occ :
    ∀ (h : ℕ) (T : PTree n) (σ : Pos n → ℝ) (v : Pos n) (s : PTree n),
      T.sub v = some s → h ≤ s.mn →
      fullV (𝕜 := ℝ) h (fun γ => Bridge.occ T σ (v ++ γ)) = Bridge.occ T σ v
  | 0, _, _, _, _, _, _ => by simp [fullV]
  | h + 1, T, σ, v, s, hsub, hmn => by
      obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by omega : 1 ≤ s.mn)
      rw [fullV, psiK_real, Bridge.occ_node hsub]
      congr 1; funext i
      have hsi : T.sub (v ++ [i]) = some (c i) := by
        rw [sub_append v [i] hsub, sub_cons, sub_nil]
      have hmni : h ≤ (c i).mn := by have := mn_node_le c i; omega
      have ih := fullV_occ h T σ (v ++ [i]) (c i) hsi hmni
      simpa [List.append_assoc] using ih

private lemma mn_cutAt_ge : ∀ (l : ℕ) (t : PTree n) (d : Pos n),
    l ≤ t.mn → l ≤ d.length → l ≤ (cutAt t d).mn
  | 0, _, _, _, _ => Nat.zero_le _
  | l + 1, _, [], _, hdl => by simp at hdl
  | l + 1, t, i :: d', htm, hdl => by
      obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by omega : 1 ≤ t.mn)
      simp only [cutAt]
      have hnode := le_mn_node (k := l) (c := fun j => if j = i then cutAt (c j) d' else c j) fun j => by
        split_ifs
        · exact mn_cutAt_ge l (c j) d' (by have := mn_node_le c j; omega) (by simp at hdl; omega)
        · have := mn_node_le c j; omega
      omega

private lemma tf_eq_fullV (hK1r : IfK1OfReal n) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (hLayout : IfLayoutPiecesOK n) {T0 : PTree n} {st σs : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {v : Pos n}
    (hv_reg : v ∈ regRootsT0 L b T0) (hnb : NotBelowOv ov v)
    (hne : ∀ a pa, ov = some (a, pa) → v ≠ a)
    (hov_len : ∀ a pa, ov = some (a, pa) → L ∣ a.length) :
    (tf (promAt T0 st) σs ov v : ℂ) =
      fullV (𝕜 := ℂ) L (fun s => (tf (promAt T0 st) σs ov (v ++ s) : ℂ)) := by
  have hStopF : StopOK L b T0 (fun _ => false) := fun _ h => by simp at h
  have hP0 := hLayout hL hb T0 (fun _ => false) hStopF st
  rw [actT, shortAt_false] at hP0
  obtain ⟨sv, hsv, hmn⟩ := hP0 v ((isRegOf_false_iff L b T0 v).2 hv_reg)
  rw [(hK1r L (fun s => tf (promAt T0 st) σs ov (v ++ s))).1]
  congr 1
  cases ov with
  | none =>
      exact (fullV_occ L (promAt T0 st) (sp σs) v sv hsv (by omega)).symm
  | some p =>
      rcases p with ⟨a, pa⟩
      have hna : ¬ (a <+: v) := fun h => hnb a pa rfl ⟨h, hne a pa rfl |>.symm⟩
      by_cases hva : v <+: a
      · have hcut : (cutAt (promAt T0 st) a).sub v = some (cutAt sv (a.drop v.length)) :=
          sub_cutAt_prefix (promAt T0 st) a v sv hva hsv
        have hadrop : L ≤ (a.drop v.length).length := by
          obtain ⟨⟨kv, hkv⟩, _, _, _, _⟩ :=
            mem_layoutT0_props hL T0.mx T0 le_rfl v .regular ((mem_regRootsT0_iff L b T0 v).1 hv_reg)
          obtain ⟨ka, hka⟩ := hov_len a pa rfl
          have hlt : v.length < a.length :=
            lt_of_le_of_ne hva.length_le (fun h => hne a pa rfl (hva.eq_of_length h))
          rw [hkv, hka] at hlt
          rw [List.length_drop, hkv, hka]
          have hkvlt : kv < ka := lt_of_mul_lt_mul_left hlt (Nat.zero_le L)
          have hstep : L * kv + L ≤ L * ka := by nlinarith
          omega
        unfold tf tvO
        exact (fullV_occ L (cutAt (promAt T0 st) a) _ v _ hcut (mn_cutAt_ge L sv _ (by omega) hadrop)).symm
      · have hcut : (cutAt (promAt T0 st) a).sub v = some sv := by
          rw [sub_cutAt_incomp (promAt T0 st) a v hva hna, hsv]
        unfold tf tvO
        exact (fullV_occ L (cutAt (promAt T0 st) a) _ v sv hcut (by omega)).symm

private lemma z4fAux_fuel_eq {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n)
    (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σs : Pos n → Bool) (w : ℂ)
    (hreg_sub : ∀ v, isRegOf L b T0 stopped v = true → ∃ sv, T0.sub v = some sv ∧ L ≤ sv.mn) :
    ∀ (f₁ f₂ : ℕ) (v : Pos n), 1 ≤ f₁ → 1 ≤ f₂ →
      T0.mx + 1 - v.length ≤ f₁ → T0.mx + 1 - v.length ≤ f₂ →
      z4fAux L b T0 stopped st ov σs w f₁ v = z4fAux L b T0 stopped st ov σs w f₂ v := by
  intro f₁
  induction f₁ with
  | zero => intro _ _ h1; omega
  | succ f₁' ih =>
    intro f₂ v _ hf₂ h1 h2
    cases f₂ with
    | zero => omega
    | succ f₂' =>
      cases ov with
      | none =>
          simp only [z4fAux]
          by_cases hreg : isRegOf L b T0 stopped v = true
          · simp only [hreg, ↓reduceIte]
            congr 2; congr 1
            refine fullV_congr L _ _ fun s hsL => ?_
            obtain ⟨sv, hsv, hmn⟩ := hreg_sub v hreg
            have hmx_le : v.length + L ≤ T0.mx := by
              have h1' := length_add_mx_sub_le v hsv
              have h2' := mn_le_mx sv; omega
            have hf1' : 1 ≤ f₁' := by omega
            have hf2' : 1 ≤ f₂' := by omega
            exact ih f₂' (v ++ s) hf1' hf2' (by rw [List.length_append, hsL]; omega)
              (by rw [List.length_append, hsL]; omega)
          · simp [hreg]
      | some p =>
          rcases p with ⟨a, pa⟩
          simp only [z4fAux]
          by_cases hva : v = a
          · simp [hva]
          · simp only [hva, ↓reduceIte]
            by_cases hreg : isRegOf L b T0 stopped v = true
            · simp only [hreg, ↓reduceIte]
              congr 2; congr 1
              refine fullV_congr L _ _ fun s hsL => ?_
              obtain ⟨sv, hsv, hmn⟩ := hreg_sub v hreg
              have hmx_le : v.length + L ≤ T0.mx := by
                have h1' := length_add_mx_sub_le v hsv
                have h2' := mn_le_mx sv; omega
              have hf1' : 1 ≤ f₁' := by omega
              have hf2' : 1 ≤ f₂' := by omega
              exact ih f₂' (v ++ s) hf1' hf2' (by rw [List.length_append, hsL]; omega)
                (by rw [List.length_append, hsL]; omega)
            · simp [hreg]

private lemma z4f_eq_recur {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} {W θ : Pos n → ℝ}
    {st σs : Pos n → Bool} {ov : Option (Pos n × ℝ)} {w : ℂ} {v : Pos n}
    (hv : isRegOf L b T0 (stoppedFn L b T0 W θ) v = true)
    (hne : ∀ a pa, ov = some (a, pa) → v ≠ a) :
    let stopped := stoppedFn L b T0 W θ
    z4f L b T0 stopped st ov σs w v =
      (tf (promAt T0 st) σs ov v : ℂ) +
        w * (fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st ov σs w (v ++ s)) -
          (tf (promAt T0 st) σs ov v : ℂ)) := by
  intro stopped
  have hreg_sub : ∀ u, isRegOf L b T0 stopped u = true → ∃ su, T0.sub u = some su ∧ L ≤ su.mn := by
    intro u hu
    have hu_reg := ((isRegOf_stoppedFn_iff L b T0 W θ u).1 hu).1
    obtain ⟨_, ⟨su, hsu, hmn⟩, _, _, _⟩ :=
      mem_layoutT0_props hL T0.mx T0 le_rfl u .regular ((mem_regRootsT0_iff L b T0 u).1 hu_reg)
    exact ⟨su, hsu, by have := hmn.1 rfl; omega⟩
  obtain ⟨sv, hsv, hmn⟩ := hreg_sub v hv
  have hmx_le : v.length + L ≤ T0.mx := by
    have := length_add_mx_sub_le v hsv; have := mn_le_mx sv; omega
  have hfuel : ∀ s : Pos n, s.length = L →
      z4fAux L b T0 stopped st ov σs w T0.mx (v ++ s) = z4f L b T0 stopped st ov σs w (v ++ s) := by
    intro s hsL
    exact z4fAux_fuel_eq hL T0 stopped st ov σs w hreg_sub T0.mx (T0.mx + 1) (v ++ s)
      (by omega) (by omega) (by rw [List.length_append, hsL]; omega)
      (by rw [List.length_append, hsL]; omega)
  cases ov with
  | none =>
      have hstep : z4f L b T0 stopped st none σs w v =
          (tf (promAt T0 st) σs none v : ℂ) +
            w * (fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped st none σs w T0.mx (v ++ s)) -
              (tf (promAt T0 st) σs none v : ℂ)) := by
        change z4fAux L b T0 stopped st none σs w (T0.mx + 1) v = _
        rw [z4fAux, if_pos hv]
      rw [hstep]
      congr 2; congr 1
      exact fullV_congr L _ _ hfuel
  | some p =>
      rcases p with ⟨a, pa⟩
      have hstep : z4f L b T0 stopped st (some (a, pa)) σs w v =
          (tf (promAt T0 st) σs (some (a, pa)) v : ℂ) +
            w * (fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped st (some (a, pa)) σs w T0.mx (v ++ s)) -
              (tf (promAt T0 st) σs (some (a, pa)) v : ℂ)) := by
        change z4fAux L b T0 stopped st (some (a, pa)) σs w (T0.mx + 1) v = _
        rw [z4fAux, if_neg (hne a pa rfl), if_pos hv]
      rw [hstep]
      congr 2; congr 1
      exact fullV_congr L _ _ hfuel

private lemma z4f_eq_of_not_reg {L b : ℕ} {T0 : PTree n} {stopped st σs : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {w : ℂ} {v : Pos n}
    (hnr : isRegOf L b T0 stopped v = false)
    (hne : ∀ a pa, ov = some (a, pa) → v ≠ a) :
    z4f L b T0 stopped st ov σs w v = (tf (actT b T0 stopped st) σs ov v : ℂ) := by
  unfold z4f
  cases ov with
  | none => simp [z4fAux, hnr]
  | some p => rcases p with ⟨a, pa⟩; simp [z4fAux, hne a pa rfl, hnr]

private lemma z4f_eq_pa_of_eq_a {L b : ℕ} {T0 : PTree n} {stopped st σs : Pos n → Bool}
    {a : Pos n} {pa : ℝ} {w : ℂ} :
    z4f L b T0 stopped st (some (a, pa)) σs w a = (pa : ℂ) := by
  simp [z4f, z4fAux]

private lemma z4fAux_eq_of_incomp_ov {L b : ℕ} (T0 : PTree n)
    (stopped st σs : Pos n → Bool) (a : Pos n) (pa : ℝ) (w : ℂ) :
    ∀ (f : ℕ) (v : Pos n), ¬ (v <+: a) → ¬ (a <+: v) →
      z4fAux L b T0 stopped st (some (a, pa)) σs w f v =
        z4fAux L b T0 stopped st none σs w f v
  | 0, v, hva, hav => by
      simp only [z4fAux, tf]; congr 1; exact tvO_eq_tv_of_incomp hva hav
  | f + 1, v, hva, hav => by
      have hne : v ≠ a := fun h => hva (h ▸ List.prefix_rfl)
      simp only [z4fAux, hne, ↓reduceIte]
      split_ifs with hreg
      · have hf0 : tf (promAt T0 st) σs (some (a, pa)) v = tf (promAt T0 st) σs none v :=
          tvO_eq_tv_of_incomp hva hav
        rw [hf0]
        congr 2; congr 1
        refine fullV_congr L _ _ fun s _ => ?_
        refine z4fAux_eq_of_incomp_ov T0 stopped st σs a pa w f (v ++ s) ?_ ?_
        · intro h; exact hva (List.prefix_append _ _ |>.trans h)
        · intro h
          rcases List.prefix_or_prefix_of_prefix h (List.prefix_append v s) with h1 | h2
          · exact hav h1
          · exact hva h2
      · simp only [tf]; congr 1; exact tvO_eq_tv_of_incomp hva hav

private lemma z4f_eq_of_incomp_ov {L b : ℕ} {T0 : PTree n}
    {stopped st σs : Pos n → Bool} {a : Pos n} {pa : ℝ} {w : ℂ} {v : Pos n}
    (hva : ¬ (v <+: a)) (hav : ¬ (a <+: v)) :
    z4f L b T0 stopped st (some (a, pa)) σs w v = z4f L b T0 stopped st none σs w v :=
  z4fAux_eq_of_incomp_ov T0 stopped st σs a pa w (T0.mx + 1) v hva hav

private lemma tf_congr_of_sub_eq {T₁ T₂ : PTree n} {σs : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {u : Pos n} (hsub : T₁.sub u = T₂.sub u)
    (hnb : NotBelowOv ov u) :
    tf T₁ σs ov u = tf T₂ σs ov u := by
  cases ov with
  | none =>
      simp only [tf, tv, Bridge.occ, hsub]
  | some p =>
      rcases p with ⟨a, pa⟩
      simp only [tf, tvO, Bridge.occ]
      by_cases hua : u <+: a
      · cases hT : T₁.sub u with
        | none =>
            have hT2 : T₂.sub u = none := hsub.symm.trans hT
            have hcut_none : ∀ (T : PTree n) (u' a' : Pos n), u' <+: a' → T.sub u' = none →
                (cutAt T a').sub u' = none := by
              intro T u' a'
              induction u' generalizing T a' with
              | nil => intro _ h; rw [sub_nil] at h; cases h
              | cons i us ih =>
                  intro hpre hsub'
                  cases T with
                  | leaf => cases a' <;> simp [cutAt, PTree.sub]
                  | node c =>
                      cases a' with
                      | nil =>
                          exact absurd hpre (by rintro ⟨t, ht⟩; simp at ht)
                      | cons j as' =>
                          obtain ⟨rfl, hpre'⟩ := List.cons_prefix_cons.mp hpre
                          simp only [cutAt, sub_cons, ↓reduceIte]
                          exact ih (c i) as' hpre' hsub'
            rw [hcut_none T₁ u a hua hT, hcut_none T₂ u a hua hT2]
        | some s =>
            have hT2 : T₂.sub u = some s := hsub.symm.trans hT
            rw [sub_cutAt_prefix T₁ a u s hua hT, sub_cutAt_prefix T₂ a u s hua hT2]
      · have hna : ¬ (a <+: u) := fun h => by
          by_cases heq : a = u
          · subst heq; exact hua List.prefix_rfl
          · exact hnb a pa rfl ⟨h, heq⟩
        rw [sub_cutAt_incomp T₁ a u hua hna, sub_cutAt_incomp T₂ a u hua hna, hsub]

private lemma sub_promAt_update_eq {T : PTree n} {st : Pos n → Bool} {q u : Pos n} {su : PTree n}
    (huq : ¬ (u <+: q)) (hsu : T.sub u = some su)
    (hpre : ∀ k < u.length, ∃ s, T.sub (u.take k) = some s ∧ 2 ≤ s.mn) :
    (promAt T (Function.update st q true)).sub u =
      (promAt T (Function.update st q false)).sub u := by
  have hpre' : ∀ k < u.length, ∀ s, T.sub (u.take k) = some s → 2 ≤ s.mn := by
    intro k hk s hs
    obtain ⟨s', hs', hmn'⟩ := hpre k hk
    rw [hs] at hs'; cases hs'; exact hmn'
  rw [sub_promAt_of_prefix_mn_ge_two u T _ su hsu hpre',
    sub_promAt_of_prefix_mn_ge_two u T _ su hsu hpre']
  congr 1
  refine promAt_congr_on_leaves su _ _ fun δ _ => ?_
  have hne : u ++ δ ≠ q := fun h => huq ⟨δ, h⟩
  rw [Function.update_of_ne hne, Function.update_of_ne hne]

private lemma notBelowOv_shell {L : ℕ} {ov : Option (Pos n × ℝ)} {v s : Pos n}
    (hL : 1 ≤ L) (hnb : NotBelowOv ov v) (hne : ∀ a pa, ov = some (a, pa) → v ≠ a)
    (hv_dvd : L ∣ v.length) (hsL : s.length = L)
    (hov_dvd : ∀ a pa, ov = some (a, pa) → L ∣ a.length) :
    NotBelowOv ov (v ++ s) := by
  intro a pa hov ⟨hau, hane⟩
  obtain ⟨kv, hkv⟩ := hv_dvd
  obtain ⟨ka, hka⟩ := hov_dvd a pa hov
  have hlt : a.length < (v ++ s).length :=
    lt_of_le_of_ne hau.length_le (fun h => hane (hau.eq_of_length h))
  rw [List.length_append, hsL, hkv, hka] at hlt
  have hka_le : ka ≤ kv := by nlinarith
  have hav : a <+: v := by
    have h1 : a = (v ++ s).take a.length := (prefix_take_eq hau).symm
    rw [h1, List.take_append_of_le_length (by rw [hka, hkv]; exact Nat.mul_le_mul_left L hka_le)]
    exact List.take_prefix _ _
  exact hnb a pa hov ⟨hav, (hne a pa hov).symm⟩

private lemma z4fAux_update_eq_of_not_prefix {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : PTree n) (W θ : Pos n → ℝ) (st σs : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (w : ℂ) (q : Pos n) (hov_dvd : ∀ a pa, ov = some (a, pa) → L ∣ a.length) :
    let stopped := stoppedFn L b T0 W θ
    ∀ (f : ℕ) (v : Pos n),
      ¬ (v <+: q) → NotBelowOv ov v →
      (∃ sv, (shortAt b T0 stopped).sub v = some sv) →
      (∃ sv0, T0.sub v = some sv0) →
      (∀ k < v.length, ∃ s, (shortAt b T0 stopped).sub (v.take k) = some s ∧ 2 ≤ s.mn) →
      (∀ k < v.length, ∃ s, T0.sub (v.take k) = some s ∧ 2 ≤ s.mn) →
      z4fAux L b T0 stopped (Function.update st q true) ov σs w f v =
        z4fAux L b T0 stopped (Function.update st q false) ov σs w f v := by
  intro stopped f
  induction f with
  | zero =>
    intro v hvq hnb ⟨sv, hsv⟩ _ hpre_sh _
    simp only [z4fAux]; congr 1
    exact tf_congr_of_sub_eq (sub_promAt_update_eq hvq hsv hpre_sh) hnb
  | succ f ih =>
    intro v hvq hnb ⟨sv, hsv⟩ ⟨sv0, hsv0⟩ hpre_sh hpre_0
    have htf_sh : tf (actT b T0 stopped (Function.update st q true)) σs ov v =
        tf (actT b T0 stopped (Function.update st q false)) σs ov v :=
      tf_congr_of_sub_eq (sub_promAt_update_eq hvq hsv hpre_sh) hnb
    have htf_0 : tf (promAt T0 (Function.update st q true)) σs ov v =
        tf (promAt T0 (Function.update st q false)) σs ov v :=
      tf_congr_of_sub_eq (sub_promAt_update_eq hvq hsv0 hpre_0) hnb
    have hstep : isRegOf L b T0 stopped v = true →
        (∀ a pa, ov = some (a, pa) → v ≠ a) →
        fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped (Function.update st q true) ov σs w f (v ++ s)) =
        fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped (Function.update st q false) ov σs w f (v ++ s)) := by
      intro hv_reg hne
      refine fullV_congr L _ _ fun s hsL => ?_
      have hv_reg0 := ((isRegOf_stoppedFn_iff L b T0 W θ v).1 hv_reg).1
      obtain ⟨hv_dvd, _, _, _, _⟩ :=
        mem_layoutT0_props hL T0.mx T0 le_rfl v .regular ((mem_regRootsT0_iff L b T0 v).1 hv_reg0)
      obtain ⟨hsh_all, h0_all⟩ := shell_prefix_mn_of_isReg hL hb hv_reg hsL
      have huvq : ¬ (v ++ s <+: q) := fun h => hvq ((List.prefix_append v s).trans h)
      have hunb : NotBelowOv ov (v ++ s) := notBelowOv_shell hL hnb hne hv_dvd hsL hov_dvd
      obtain ⟨su, hsu, _⟩ := hsh_all (v ++ s).length le_rfl
      rw [List.take_length] at hsu
      obtain ⟨su0, hsu0, _⟩ := h0_all (v ++ s).length le_rfl
      rw [List.take_length] at hsu0
      exact ih (v ++ s) huvq hunb ⟨su, hsu⟩ ⟨su0, hsu0⟩
        (fun k hk => by obtain ⟨w', hw', hmn'⟩ := hsh_all k hk.le; exact ⟨w', hw', by omega⟩)
        (fun k hk => by obtain ⟨w', hw', hmn'⟩ := h0_all k hk.le; exact ⟨w', hw', by omega⟩)
    cases ov with
    | none =>
        simp only [z4fAux]
        split_ifs with hv_reg
        · rw [htf_0, hstep hv_reg (fun _ _ h => nomatch h)]
        · rw [htf_sh]
    | some p =>
        rcases p with ⟨a, pa⟩
        simp only [z4fAux]
        split_ifs with hva hv_reg
        · rfl
        · rw [htf_0, hstep hv_reg (fun a' pa' h => by cases h; exact hva)]
        · rw [htf_sh]

private lemma z4f_update_eq_of_not_prefix {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} {W θ : Pos n → ℝ} {st σs : Pos n → Bool} {ov : Option (Pos n × ℝ)}
    {w : ℂ} {q v s : Pos n}
    (hv : isRegOf L b T0 (stoppedFn L b T0 W θ) v = true) (hsL : s.length = L)
    (hnb : NotBelowOv ov v) (hne : ∀ a pa, ov = some (a, pa) → v ≠ a)
    (hov_dvd : ∀ a pa, ov = some (a, pa) → L ∣ a.length)
    (huq : ¬ (v ++ s <+: q)) :
    let stopped := stoppedFn L b T0 W θ
    z4f L b T0 stopped (Function.update st q true) ov σs w (v ++ s) =
      z4f L b T0 stopped (Function.update st q false) ov σs w (v ++ s) ∧
    tf (promAt T0 (Function.update st q true)) σs ov (v ++ s) =
      tf (promAt T0 (Function.update st q false)) σs ov (v ++ s) := by
  intro stopped
  have hv_reg0 := ((isRegOf_stoppedFn_iff L b T0 W θ v).1 hv).1
  obtain ⟨hv_dvd, _, _, _, _⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl v .regular ((mem_regRootsT0_iff L b T0 v).1 hv_reg0)
  obtain ⟨hsh_all, h0_all⟩ := shell_prefix_mn_of_isReg hL hb hv hsL
  have hunb : NotBelowOv ov (v ++ s) := notBelowOv_shell hL hnb hne hv_dvd hsL hov_dvd
  obtain ⟨su, hsu, _⟩ := hsh_all (v ++ s).length le_rfl
  rw [List.take_length] at hsu
  obtain ⟨su0, hsu0, _⟩ := h0_all (v ++ s).length le_rfl
  rw [List.take_length] at hsu0
  refine ⟨z4fAux_update_eq_of_not_prefix hL hb T0 W θ st σs ov w q hov_dvd (T0.mx + 1) (v ++ s)
      huq hunb ⟨su, hsu⟩ ⟨su0, hsu0⟩
      (fun k hk => by obtain ⟨w', hw', hmn'⟩ := hsh_all k hk.le; exact ⟨w', hw', by omega⟩)
      (fun k hk => by obtain ⟨w', hw', hmn'⟩ := h0_all k hk.le; exact ⟨w', hw', by omega⟩), ?_⟩
  exact tf_congr_of_sub_eq
    (sub_promAt_update_eq huq hsu0 fun k hk => by
      obtain ⟨w', hw', hmn'⟩ := h0_all k hk.le; exact ⟨w', hw', by omega⟩)
    hunb

private lemma actT_sub_eq_promAt_sub_of_last {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ} {st : Pos n → Bool} {v s : Pos n}
    (hv : isRegOf L b T0 (stoppedFn L b T0 W θ) v = true) (hsL : s.length = L)
    (hu_not_reg : v ++ s ∉ regRootsT0 L b T0) :
    let stopped := stoppedFn L b T0 W θ
    (∃ su0, T0.sub (v ++ s) = some su0 ∧ su0.mx ≤ Blast L b) ∧
    (shortAt b T0 stopped).sub (v ++ s) = T0.sub (v ++ s) ∧
    (actT b T0 stopped st).sub (v ++ s) = (promAt T0 st).sub (v ++ s) := by
  intro stopped
  have hv_reg0 := ((isRegOf_stoppedFn_iff L b T0 W θ v).1 hv).1
  obtain ⟨su0, kind, hsu0, hkor, hkind_mem⟩ :=
    layoutT0_shell_child hL T0.mx T0 le_rfl v s ((mem_regRootsT0_iff L b T0 v).1 hv_reg0) hsL
  have hkind_last : kind = .last := by
    rcases hkor with rfl | rfl
    · exact absurd ((mem_regRootsT0_iff L b T0 _).2 hkind_mem) hu_not_reg
    · rfl
  subst hkind_last
  obtain ⟨_, ⟨su0', hsu0', hnotreg⟩, _, hno_reg_below, _⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl (v ++ s) .last hkind_mem
  rw [hsu0] at hsu0'; cases hsu0'
  have hsu0_mx : su0.mx ≤ Blast L b := by
    have hbal_u : Balanced 4 su0 := hbal.sub (v ++ s) hsu0
    have hmn_lt : ¬ (L + b + 2 ≤ su0.mn) := fun h => by
      have := hnotreg.2 h; cases this
    exact last_piece_le hbal_u hmn_lt
  have hno_strict : ∀ k < (v ++ s).length, stopped ((v ++ s).take k) = false := by
    intro k hk
    by_cases hkv : k ≤ v.length
    · rw [List.take_append_of_le_length hkv]
      exact no_strict_stop_of_isReg hL hv (v.take k) (List.take_prefix k v)
    · have htake : (v ++ s).take k = v ++ s.take (k - v.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      rw [htake]
      exact stoppedFn_eq_false_of_lt_shell hL hv (s.take (k - v.length))
        (by rw [List.length_take]; rw [List.length_append, hsL] at hk; omega)
  have hno_below : ∀ δ : Pos n, stopped ((v ++ s) ++ δ) = false := by
    intro δ
    by_contra hst
    have hst' : stopped ((v ++ s) ++ δ) = true := by cases h' : stopped ((v ++ s) ++ δ) <;> simp_all
    have hreg := (mem_stopSet_iff.1 (stoppedFn_eq_true_iff.1 hst')).1
    exact hno_reg_below rfl ((v ++ s) ++ δ) (List.prefix_append _ _)
      ((mem_regRootsT0_iff L b T0 _).1 hreg)
  have hsh_eq : (shortAt b T0 stopped).sub (v ++ s) = some su0 := by
    rw [sub_shortAt_of_no_strict_stop b (v ++ s) T0 stopped su0 hsu0 hno_strict,
      shortAt_eq_self_of_no_stop b su0 _ hno_below]
  obtain ⟨hsh_all, h0_all⟩ := shell_prefix_mn_of_isReg hL hb hv hsL
  have hact_eq : (actT b T0 stopped st).sub (v ++ s) = (promAt T0 st).sub (v ++ s) := by
    unfold actT
    rw [sub_promAt_of_prefix_mn_ge_two (v ++ s) (shortAt b T0 stopped) st su0 hsh_eq
        (fun k hk w hw => by
          obtain ⟨w', hw', hmn'⟩ := hsh_all k hk.le
          rw [hw] at hw'; cases hw'; omega),
      sub_promAt_of_prefix_mn_ge_two (v ++ s) T0 st su0 hsu0
        (fun k hk w hw => by
          obtain ⟨w', hw', hmn'⟩ := h0_all k hk.le
          rw [hw] at hw'; cases hw'; omega)]
  exact ⟨⟨su0, hsu0, hsu0_mx⟩, by rw [hsh_eq, hsu0], hact_eq⟩

private lemma z4f_eq_f0_of_not_regRoot {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ}
    {st σs : Pos n → Bool} {ov : Option (Pos n × ℝ)} {w : ℂ} {v s : Pos n}
    (hv : isRegOf L b T0 (stoppedFn L b T0 W θ) v = true) (hsL : s.length = L)
    (hu_not_reg : v ++ s ∉ regRootsT0 L b T0)
    (hnb : NotBelowOv ov (v ++ s)) (hne : ∀ a pa, ov = some (a, pa) → v ++ s ≠ a) :
    let stopped := stoppedFn L b T0 W θ
    z4f L b T0 stopped st ov σs w (v ++ s) = (tf (promAt T0 st) σs ov (v ++ s) : ℂ) := by
  intro stopped
  have hnr : isRegOf L b T0 stopped (v ++ s) = false := by
    cases h : isRegOf L b T0 stopped (v ++ s)
    · rfl
    · exact absurd ((isRegOf_stoppedFn_iff L b T0 W θ _).1 h).1 hu_not_reg
  rw [z4f_eq_of_not_reg hnr hne]
  congr 1
  exact tf_congr_of_sub_eq (actT_sub_eq_promAt_sub_of_last hL hb hbal hv hsL hu_not_reg).2.2 hnb

private lemma tvO_mem_sandI_of_reach (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} {W θ : Pos n → ℝ} {st σs : Pos n → Bool} {a : Pos n}
    (hreach : Reach L (isRegOf L b T0 (stoppedFn L b T0 W θ)) a) :
    ∀ k ≤ a.length, tvO (promAt T0 st) σs a (pN n) (a.take k) ∈ SCAng.sandI (n + 1) b := by
  obtain ⟨m, hm1, halen, hreg_a⟩ := hreach
  have hsp01 : ∀ δ, 0 ≤ sp σs δ ∧ sp σs δ ≤ 1 := fun δ => by
    unfold sp bv; split_ifs <;> norm_num
  have hprefix_prom : ∀ k ≤ a.length,
      ∃ s, (promAt T0 st).sub (a.take k) = some s ∧ b + 1 ≤ s.mn := by
    intro k hk
    by_cases hka : k = a.length
    · subst hka
      have hlast : isRegOf L b T0 (stoppedFn L b T0 W θ) (a.take ((m - 1) * L)) = true :=
        hreg_a (m - 1) (by omega)
      have ha_eq : a.take a.length = a.take ((m - 1) * L) ++ a.drop ((m - 1) * L) := by
        rw [List.take_length, List.take_append_drop]
      have hdropL : (a.drop ((m - 1) * L)).length = L := by
        rw [List.length_drop, halen]
        cases m with | zero => omega | succ m' => simp [Nat.add_mul]
      obtain ⟨_, h0_all⟩ := shell_prefix_mn_of_isReg hL hb hlast hdropL
      rw [ha_eq]
      obtain ⟨su, hsu, hmn⟩ := h0_all _ le_rfl
      rw [List.take_length] at hsu
      have hprom := sub_promAt_of_prefix_mn_ge_two _ T0 st su hsu fun j hj w hw => by
        obtain ⟨w', hw', hmn'⟩ := h0_all j hj.le; rw [hw] at hw'; cases hw'; omega
      have hmp := mn_le_prom (prom_promAt su (fun δ => st ((a.take ((m - 1) * L) ++ a.drop ((m - 1) * L)) ++ δ)))
      exact ⟨_, hprom, by omega⟩
    · have hlt : k < a.length := lt_of_le_of_ne hk hka
      set q := k / L
      have hqm : q < m := by
        rw [halen] at hlt
        exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith)
      have hq_isReg := hreg_a q hqm
      have hq_le : q * L ≤ k := Nat.div_mul_le_self k L
      have htake_eq : a.take k = a.take (q * L) ++ (a.take k).drop (q * L) := by
        conv_lhs => rw [← List.take_append_drop (q * L) (a.take k)]
        rw [List.take_take, min_eq_left hq_le]
      have hremL : ((a.take k).drop (q * L)).length < L := by
        rw [List.length_drop, List.length_take, min_eq_left hk]
        have hdm := Nat.div_add_mod k L
        have hmod := Nat.mod_lt k (show 0 < L by omega)
        have hqeq : q * L + k % L = k := by dsimp [q]; rw [mul_comm]; exact hdm
        omega
      set pad : Pos n := (a.take k).drop (q * L) ++ List.replicate (L - ((a.take k).drop (q * L)).length) ⟨0, Nat.succ_pos n⟩
      have hpadL : pad.length = L := by
        dsimp [pad]; rw [List.length_append, List.length_replicate]; omega
      obtain ⟨_, h0_all⟩ := shell_prefix_mn_of_isReg hL hb hq_isReg hpadL
      have hqlen : (a.take (q * L)).length = q * L := by
        rw [List.length_take, min_eq_left (by rw [halen]; exact Nat.mul_le_mul_right L hqm.le)]
      have htake_pad : a.take k = (a.take (q * L) ++ pad).take k := by
        conv_rhs => rw [List.take_append, List.take_of_length_le (by rw [hqlen]; exact hq_le)]
        rw [htake_eq]; congr 1
        dsimp [pad]
        have h1 : k - (a.take (q * L)).length = ((a.take k).drop (q * L)).length := by
          rw [hqlen, List.length_drop, List.length_take, min_eq_left hk]
        rw [h1, List.take_left]
      have hk_le : k ≤ (a.take (q * L) ++ pad).length := by
        rw [List.length_append, hqlen, hpadL]
        have hdm := Nat.div_add_mod k L
        have hmod := Nat.mod_lt k (show 0 < L by omega)
        have hqeq : q * L + k % L = k := by dsimp [q]; rw [mul_comm]; exact hdm
        omega
      obtain ⟨su, hsu, hmn⟩ := h0_all k hk_le
      rw [← htake_pad] at hsu
      have hprom := sub_promAt_of_prefix_mn_ge_two (a.take k) T0 st su hsu fun j hj w hw => by
        have hjk : j ≤ (a.take (q * L) ++ pad).length := by
          rw [List.length_take, min_eq_left hk] at hj; omega
        have htake_j : (a.take k).take j = (a.take (q * L) ++ pad).take j := by
          rw [htake_pad, List.take_take, min_eq_left (by rw [List.length_take, min_eq_left hk] at hj; omega)]
        obtain ⟨w', hw', hmn'⟩ := h0_all j hjk
        rw [htake_j] at hw; rw [hw] at hw'; cases hw'; omega
      have hmp := mn_le_prom (prom_promAt su (fun δ => st (a.take k ++ δ)))
      exact ⟨_, hprom, by omega⟩
  have hside_prom : ∀ k < a.length, ∀ i : Fin (n + 1),
      ∃ s, (promAt T0 st).sub (a.take k ++ [i]) = some s ∧ b + 1 ≤ s.mn := by
    intro k hk i
    set q := k / L
    have hqm : q < m := by
      rw [halen] at hk
      exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith)
    have hq_isReg := hreg_a q hqm
    have hq_le : q * L ≤ k := Nat.div_mul_le_self k L
    have htake_eq : a.take k = a.take (q * L) ++ (a.take k).drop (q * L) := by
      conv_lhs => rw [← List.take_append_drop (q * L) (a.take k)]
      rw [List.take_take, min_eq_left hq_le]
    have hremL : ((a.take k).drop (q * L)).length + 1 ≤ L := by
      rw [List.length_drop, List.length_take, min_eq_left hk.le]
      have hdm := Nat.div_add_mod k L
      have hmod := Nat.mod_lt k (show 0 < L by omega)
      have hqeq : q * L + k % L = k := by dsimp [q]; rw [mul_comm]; exact hdm
      omega
    set pref := (a.take k).drop (q * L) ++ [i]
    set pad : Pos n := pref ++ List.replicate (L - pref.length) ⟨0, Nat.succ_pos n⟩
    have hpadL : pad.length = L := by
      dsimp [pad, pref]; rw [List.length_append, List.length_replicate, List.length_append,
        List.length_singleton]; omega
    obtain ⟨_, h0_all⟩ := shell_prefix_mn_of_isReg hL hb hq_isReg hpadL
    have hqlen : (a.take (q * L)).length = q * L := by
      rw [List.length_take, min_eq_left (by rw [halen]; exact Nat.mul_le_mul_right L hqm.le)]
    have hlen_p : (a.take k ++ [i]).length = k + 1 := by
      rw [List.length_append, List.length_take, min_eq_left hk.le, List.length_singleton]
    have htake_pad : a.take k ++ [i] = (a.take (q * L) ++ pad).take (k + 1) := by
      conv_rhs => rw [List.take_append, List.take_of_length_le (by rw [hqlen]; omega)]
      rw [htake_eq, List.append_assoc]; congr 1
      dsimp [pad, pref]
      have h1 : k + 1 - (a.take (q * L)).length = ((a.take k).drop (q * L) ++ [i]).length := by
        rw [hqlen, List.length_append, List.length_drop, List.length_take, min_eq_left hk.le,
          List.length_singleton]; omega
      rw [h1, List.take_left]
    have hk1_le : k + 1 ≤ (a.take (q * L) ++ pad).length := by
      rw [List.length_append, hqlen, hpadL]
      have hdm := Nat.div_add_mod k L
      have hmod := Nat.mod_lt k (show 0 < L by omega)
      have hqeq : q * L + k % L = k := by dsimp [q]; rw [mul_comm]; exact hdm
      omega
    obtain ⟨su, hsu, hmn⟩ := h0_all (k + 1) hk1_le
    rw [← htake_pad] at hsu
    have hprom := sub_promAt_of_prefix_mn_ge_two (a.take k ++ [i]) T0 st su hsu fun j hj w hw => by
      rw [hlen_p] at hj
      have htake_j : (a.take k ++ [i]).take j = (a.take (q * L) ++ pad).take j := by
        rw [htake_pad, List.take_take, min_eq_left (by omega)]
      obtain ⟨w', hw', hmn'⟩ := h0_all j (by omega)
      rw [htake_j] at hw; rw [hw] at hw'; cases hw'; omega
    have hmp := mn_le_prom (prom_promAt su (fun δ => st ((a.take k ++ [i]) ++ δ)))
    exact ⟨_, hprom, by omega⟩
  have key : ∀ d k : ℕ, k + d = a.length →
      tvO (promAt T0 st) σs a (pN n) (a.take k) ∈ SCAng.sandI (n + 1) b := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hka : k = a.length := by omega
      subst hka; rw [List.take_length]
      obtain ⟨sa, hsa, _⟩ := hprefix_prom a.length le_rfl
      rw [List.take_length] at hsa
      rw [tvO_self hsa]
      simpa [pN] using SCAng.sand_fixed hd (show 1 ≤ b by omega)
    | succ d ih =>
      intro k hk
      have hklt : k < a.length := by omega
      obtain ⟨sk, hsk, hmn_sk⟩ := hprefix_prom k hklt.le
      have hcut_k : (cutAt (promAt T0 st) a).sub (a.take k) =
          some (cutAt sk (a.drop (a.take k).length)) :=
        sub_cutAt_prefix (promAt T0 st) a (a.take k) sk (List.take_prefix k a) hsk
      have hdrop_ne : a.drop (a.take k).length ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_drop, List.length_take, min_eq_left hklt.le, List.length_nil] at this; omega
      obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by omega : 1 ≤ sk.mn)
      cases hdrop : a.drop (a.take k).length with
      | nil => exact absurd hdrop hdrop_ne
      | cons j rest =>
          have hcut_node : (cutAt (promAt T0 st) a).sub (a.take k) =
              some (node (fun i => if i = j then cutAt (c i) rest else c i)) := by
            rw [hcut_k, hdrop, cutAt]
          have hrecur := Bridge.occ_node hcut_node (σ := fun δ => if δ = a then pN n else sp σs δ)
          change tvO (promAt T0 st) σs a (pN n) (a.take k) = _ at hrecur
          rw [hrecur]
          refine SC.Proj.K5.fwdV_sand hd (show 1 ≤ b by omega) _ fun i => ?_
          by_cases hij : i = j
          · subst hij
            have hstep : a.take k ++ [i] = a.take (k + 1) := by
              have hlen_tk : (a.take k).length = k := by rw [List.length_take, min_eq_left hklt.le]
              have h1 : a.take k ++ i :: rest = a := by
                rw [← hdrop, hlen_tk, List.take_append_drop]
              have h2 : (a.take k ++ i :: rest).take (k + 1) = a.take k ++ [i] := by
                rw [List.take_append, hlen_tk, show k + 1 - k = 1 by omega,
                  List.take_of_length_le (by omega)]
                rfl
              exact h2.symm.trans (congrArg (List.take (k + 1)) h1)
            rw [hstep]
            exact ih (k + 1) (by omega)
          · have hnot_pre1 : ¬ (a.take k ++ [i] <+: a) := by
              intro hpre
              have hlen_tk : (a.take k).length = k := by rw [List.length_take, min_eq_left hklt.le]
              obtain ⟨t, ht⟩ := hpre
              have h1 : a.take k ++ j :: rest = a := by
                rw [← hdrop, hlen_tk, List.take_append_drop]
              rw [List.append_assoc] at ht
              have h2 := List.append_cancel_left (ht.trans h1.symm)
              simp at h2
              exact hij h2.1
            have hnot_pre2 : ¬ (a <+: a.take k ++ [i]) := by
              intro hpre
              have hlen := hpre.length_le
              rw [List.length_append, List.length_take, min_eq_left hklt.le, List.length_singleton] at hlen
              exact hnot_pre1 (by rw [← hpre.eq_of_length (by rw [List.length_append, List.length_take, min_eq_left hklt.le, List.length_singleton]; omega)])
            have heq_tv : tvO (promAt T0 st) σs a (pN n) (a.take k ++ [i]) =
                tv (promAt T0 st) σs (a.take k ++ [i]) :=
              tvO_eq_tv_of_incomp hnot_pre1 hnot_pre2
            change tvO (promAt T0 st) σs a (pN n) (a.take k ++ [i]) ∈ SCAng.sandI (n + 1) b
            rw [heq_tv]
            obtain ⟨si, hsi, hmn_si⟩ := hside_prom k hklt i
            have hcrit : SCAng.IsCritOccTree (n + 1) b (Bridge.occ si (fun δ => sp σs ((a.take k ++ [i]) ++ δ))) :=
              Bridge.isCritOccTree_of_noPinBelow hd ((noPinBelow_iff b si).2 (by omega))
                (fun δ => hsp01 _)
            have hmem := SCAng.sand_mem hd (show 1 ≤ b by omega) hcrit
            have hval : Bridge.occ si (fun δ => sp σs ((a.take k ++ [i]) ++ δ)) [] =
                tv (promAt T0 st) σs (a.take k ++ [i]) := by
              unfold tv Bridge.occ; rw [hsi]; simp
            rwa [← hval]
  intro k hk
  exact key (a.length - k) k (by omega)

private lemma shell_mem_ball_half (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {lam σ r_eff : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hσlam : σ ≤ 4 * lam) (hr : 0 < r_eff)
    (hsand_near : ∀ x ∈ SCAng.sandI (n + 1) b, |x - pN n| < r_eff / 4)
    (hsand_w : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| < r_eff / 8)
    {T0 : PTree n} (hbal : Balanced 4 T0)
    {Ostar : Finset ℕ} {mult : ℕ → ℕ} {isWit : Pos n → ℕ → Prop} {θ : Pos n → ℝ}
    (hθ : ThOK θ) (hmult : MultOK Ostar mult)
    {st σs : Pos n → Bool} {ov : Option (Pos n × ℝ)} {w : ℂ}
    (hov : OvOK L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) ov)
    (hz5_est : ∀ u ∈ regRootsT0 L b T0,
      isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ u →
      NotBelowOv ov u →
      ‖z4f L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) st ov σs w u -
          (tf (promAt T0 st) σs ov u : ℂ)‖ ≤
        |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
          ∑ y ∈ (stopSet L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ).filter (fun y => u <+: y),
            dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)))
    {v : Pos n}
    (hv : isRegOf L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) v = true)
    (hnb : NotBelowOv ov v) (hne : ∀ a pa, ov = some (a, pa) → v ≠ a) :
    let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
    let stopped := stoppedFn L b T0 W θ
    (fun s : ShellIx n L => (tf (promAt T0 st) σs ov (v ++ s.1) : ℂ)) ∈
      ball (neut n L) (r_eff / 2) ∧
    (fun s : ShellIx n L => z4f L b T0 stopped st ov σs w (v ++ s.1)) ∈
      ball (neut n L) (r_eff / 2) := by
  intro W stopped
  have hsp01 : ∀ δ, 0 ≤ sp σs δ ∧ sp σs δ ≤ 1 := fun δ => by
    unfold sp bv; split_ifs <;> norm_num
  have hov_dvd : ∀ a pa, ov = some (a, pa) → L ∣ a.length := by
    intro a pa h; obtain ⟨_, m, _, hm, _⟩ := hov a pa h; exact ⟨m, by rw [hm, mul_comm]⟩
  have hv_reg0 := ((isRegOf_stoppedFn_iff L b T0 W θ v).1 hv).1
  obtain ⟨hv_dvd, _, _, _, _⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl v .regular ((mem_regRootsT0_iff L b T0 v).1 hv_reg0)
  have hf0_lt : ∀ s : ShellIx n L,
      ‖(tf (promAt T0 st) σs ov (v ++ s.1) : ℂ) - ((pN n : ℝ) : ℂ)‖ < r_eff / 4 := by
    intro s
    have hunb : NotBelowOv ov (v ++ s.1) := notBelowOv_shell hL hnb hne hv_dvd s.2 hov_dvd
    obtain ⟨_, h0_all⟩ := shell_prefix_mn_of_isReg hL hb hv s.2
    obtain ⟨su0, hsu0, hmn0⟩ := h0_all (v ++ s.1).length le_rfl
    rw [List.take_length] at hsu0
    have hprom_u := sub_promAt_of_prefix_mn_ge_two (v ++ s.1) T0 st su0 hsu0 fun k hk u' hu' => by
      obtain ⟨w', hw', hmn'⟩ := h0_all k hk.le; rw [hu'] at hw'; cases hw'; omega
    have hmn_prom : b + 1 ≤ (promAt su0 (fun δ => st ((v ++ s.1) ++ δ))).mn := by
      have := mn_le_prom (prom_promAt su0 (fun δ => st ((v ++ s.1) ++ δ))); omega
    have hsand : tf (promAt T0 st) σs ov (v ++ s.1) ∈ SCAng.sandI (n + 1) b := by
      cases ov with
      | none =>
          have hcrit : SCAng.IsCritOccTree (n + 1) b
              (Bridge.occ (promAt su0 (fun δ => st ((v ++ s.1) ++ δ))) (fun δ => sp σs ((v ++ s.1) ++ δ))) :=
            Bridge.isCritOccTree_of_noPinBelow hd ((noPinBelow_iff b _).2 (by omega)) (fun δ => hsp01 _)
          have hmem := SCAng.sand_mem hd (show 1 ≤ b by omega) hcrit
          have hval : Bridge.occ (promAt su0 (fun δ => st ((v ++ s.1) ++ δ)))
              (fun δ => sp σs ((v ++ s.1) ++ δ)) [] = tf (promAt T0 st) σs none (v ++ s.1) := by
            simp only [tf, tv, Bridge.occ, hprom_u, sub_nil, List.nil_append]
          rwa [← hval]
      | some p =>
          rcases p with ⟨a, pa⟩
          obtain ⟨rfl, hreach_a⟩ := hov a pa rfl
          by_cases hua : v ++ s.1 <+: a
          · have htake : v ++ s.1 = a.take (v ++ s.1).length := (prefix_take_eq hua).symm
            have hmem := tvO_mem_sandI_of_reach hd hL hb (st := st) (σs := σs) hreach_a
              (v ++ s.1).length hua.length_le
            rwa [← htake] at hmem
          · have hna : ¬ (a <+: v ++ s.1) := fun h => by
              by_cases heq : a = v ++ s.1
              · subst heq; exact hua List.prefix_rfl
              · exact hunb a (pN n) rfl ⟨h, heq⟩
            have heq_tv : tf (promAt T0 st) σs (some (a, pN n)) (v ++ s.1) =
                tv (promAt T0 st) σs (v ++ s.1) := tvO_eq_tv_of_incomp hua hna
            rw [heq_tv]
            have hcrit : SCAng.IsCritOccTree (n + 1) b
                (Bridge.occ (promAt su0 (fun δ => st ((v ++ s.1) ++ δ))) (fun δ => sp σs ((v ++ s.1) ++ δ))) :=
              Bridge.isCritOccTree_of_noPinBelow hd ((noPinBelow_iff b _).2 (by omega)) (fun δ => hsp01 _)
            have hmem := SCAng.sand_mem hd (show 1 ≤ b by omega) hcrit
            have hval : Bridge.occ (promAt su0 (fun δ => st ((v ++ s.1) ++ δ)))
                (fun δ => sp σs ((v ++ s.1) ++ δ)) [] = tv (promAt T0 st) σs (v ++ s.1) := by
              simp only [tv, Bridge.occ, hprom_u, sub_nil, List.nil_append]
            rwa [← hval]
    have hnorm : ‖(tf (promAt T0 st) σs ov (v ++ s.1) : ℂ) - ((pN n : ℝ) : ℂ)‖ =
        |tf (promAt T0 st) σs ov (v ++ s.1) - pN n| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact hsand_near _ hsand
  constructor
  · rw [mem_ball, dist_pi_lt_iff (by linarith)]
    intro s
    rw [dist_eq_norm]
    exact lt_trans (hf0_lt s) (by linarith)
  · rw [mem_ball, dist_pi_lt_iff (by linarith)]
    intro s
    rw [dist_eq_norm]
    have hunb : NotBelowOv ov (v ++ s.1) := notBelowOv_shell hL hnb hne hv_dvd s.2 hov_dvd
    by_cases heqa : ∃ a pa, ov = some (a, pa) ∧ v ++ s.1 = a
    · obtain ⟨a, pa, hov_eq, hua⟩ := heqa
      obtain ⟨rfl, _⟩ := hov a pa hov_eq
      rw [hov_eq, hua, z4f_eq_pa_of_eq_a]; simp [neut]; linarith
    · push Not at heqa
      by_cases hreg_u : v ++ s.1 ∈ regRootsT0 L b T0
      · have hreach_u : isReached L b T0 W θ (v ++ s.1) := isReached_shell_child hL hv s.2 hreg_u
        have hdiff := hz5_est (v ++ s.1) hreg_u hreach_u hunb
        have hsum2 := stopSet_sum_le_two hd (L := L) (b := b) hlam hlam1 hσlam hθ hmult hreg_u hreach_u
        have hdiff_lt : ‖z4f L b T0 stopped st ov σs w (v ++ s.1) -
            (tf (promAt T0 st) σs ov (v ++ s.1) : ℂ)‖ < r_eff / 4 := by
          have hw0 : 0 ≤ |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| := abs_nonneg _
          have h1 : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
              ∑ y ∈ (stopSet L b T0 W θ).filter (fun y => v ++ s.1 <+: y),
                dpow n ((1 - σ / 4) * ((y.length - (v ++ s.1).length : ℕ) : ℝ)) ≤
              |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| * 2 :=
            mul_le_mul_of_nonneg_left hsum2 hw0
          linarith
        have htri := norm_sub_le
          (z4f L b T0 stopped st ov σs w (v ++ s.1) - (tf (promAt T0 st) σs ov (v ++ s.1) : ℂ))
          (((pN n : ℝ) : ℂ) - (tf (promAt T0 st) σs ov (v ++ s.1) : ℂ))
        have hsimp : (z4f L b T0 stopped st ov σs w (v ++ s.1) - (tf (promAt T0 st) σs ov (v ++ s.1) : ℂ)) -
            (((pN n : ℝ) : ℂ) - (tf (promAt T0 st) σs ov (v ++ s.1) : ℂ)) =
            z4f L b T0 stopped st ov σs w (v ++ s.1) - ((pN n : ℝ) : ℂ) := by ring
        rw [hsimp, norm_sub_rev ((pN n : ℝ) : ℂ)] at htri
        have hf0_s := hf0_lt s
        dsimp [neut]; linarith
      · rw [z4f_eq_f0_of_not_regRoot hL hb hbal hv s.2 hreg_u hunb (fun a pa h => heqa a pa h)]
        exact lt_trans (hf0_lt s) (by linarith)

end Z4fHelpers

/-! ## 5. Single-site propagation along `[] → a` (switch-only and mixed `∇_q`) -/

section SwitchProp

variable {n : ℕ}

/-- Switch-only propagation along the reached chain `[] → a` (`shortening.md:95–97`). -/
private lemma prop_switch_first (hd : 2 ≤ n + 1) (hK1r : IfK1OfReal n) (hLayout : IfLayoutPiecesOK n)
    {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) {σ r_eff τ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (hr : 0 < r_eff) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hτ_contr : (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) ≤ dpow n ((1 - σ / 4) * (L : ℝ)))
    (hpsi_lip : ∀ x ∈ ball (neut n L) r_eff, ∀ y ∈ ball (neut n L) r_eff,
      ‖fullV (𝕜 := ℂ) L (extV x) - fullV (𝕜 := ℂ) L (extV y)‖ ≤
        dpow n ((1 - σ / 8) * (L : ℝ)) * ∑ s : ShellIx n L, ‖x s - y s‖)
    {T0 : PTree n} {W θ : Pos n → ℝ} {st σs : Pos n → Bool} {a : Pos n} {w : ℂ}
    (hw : ‖w‖ ≤ 1 + τ)
    (hreach : Reach L (isRegOf L b T0 (stoppedFn L b T0 W θ)) a)
    (hball : ∀ ov : Option (Pos n × ℝ), (ov = none ∨ ov = some (a, pN n)) →
      ∀ v : Pos n, isRegOf L b T0 (stoppedFn L b T0 W θ) v = true →
        NotBelowOv ov v → (∀ a' pa', ov = some (a', pa') → v ≠ a') →
        (fun s : ShellIx n L => (tf (promAt T0 st) σs ov (v ++ s.1) : ℂ)) ∈ ball (neut n L) (r_eff / 2) ∧
        (fun s : ShellIx n L => z4f L b T0 (stoppedFn L b T0 W θ) st ov σs w (v ++ s.1)) ∈ ball (neut n L) (r_eff / 2))
    (hr_le : r_eff ≤ 2) :
    let stopped := stoppedFn L b T0 W θ
    let ov := some (a, pN n)
    ∀ (m : ℕ), 1 ≤ m → a.length = m * L →
      (∀ j < m, isRegOf L b T0 stopped (a.take (j * L)) = true) →
      ∀ j ≤ m,
        ‖(tf (promAt T0 st) σs ov (a.take (j * L)) : ℂ) -
            (tf (promAt T0 st) σs none (a.take (j * L)) : ℂ)‖ ≤
          dpow n ((1 - σ / 8) * (((m - j) * L : ℕ) : ℝ)) ∧
        ‖z4f L b T0 stopped st ov σs w (a.take (j * L)) -
            z4f L b T0 stopped st none σs w (a.take (j * L))‖ ≤
          (1 + 3 * ((m - j : ℕ) : ℝ)) * dpow n ((1 - σ / 4) * (((m - j) * L : ℕ) : ℝ)) := by
  intro stopped ov m hm1 halen hreg_a
  have hsub_ball : ball (neut n L) (r_eff / 2) ⊆ ball (neut n L) r_eff :=
    ball_subset_ball (by linarith)
  have hov_dvd : ∀ a' pa', ov = some (a', pa') → L ∣ a'.length := fun a' pa' h => by
    dsimp only [ov] at h; cases h; exact ⟨m, by rw [halen, mul_comm]⟩
  have key : ∀ d j : ℕ, j + d = m →
      ‖(tf (promAt T0 st) σs ov (a.take (j * L)) : ℂ) -
          (tf (promAt T0 st) σs none (a.take (j * L)) : ℂ)‖ ≤
        dpow n ((1 - σ / 8) * ((d * L : ℕ) : ℝ)) ∧
      ‖z4f L b T0 stopped st ov σs w (a.take (j * L)) -
          z4f L b T0 stopped st none σs w (a.take (j * L))‖ ≤
        (1 + 3 * (d : ℝ)) * dpow n ((1 - σ / 4) * ((d * L : ℕ) : ℝ)) := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hjm : j = m := by omega
      rw [hjm]
      have ha_eq : a.take (m * L) = a := by rw [← halen, List.take_length]
      rw [ha_eq]
      simp only [Nat.zero_mul, Nat.cast_zero, mul_zero, dpow_zero, add_zero, mul_one]
      have hprev := hreg_a (m - 1) (by omega)
      have ha_split : a = a.take ((m - 1) * L) ++ a.drop ((m - 1) * L) := (List.take_append_drop _ a).symm
      have hdropL : (a.drop ((m - 1) * L)).length = L := by
        rw [List.length_drop, halen]
        cases m with | zero => omega | succ m' => simp [Nat.add_mul]
      let s_last : ShellIx n L := ⟨a.drop ((m - 1) * L), hdropL⟩
      have hb_none := hball none (Or.inl rfl) (a.take ((m - 1) * L)) hprev
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      have hf0_a : ‖(tf (promAt T0 st) σs none a : ℂ) - ((pN n : ℝ) : ℂ)‖ < r_eff / 2 := by
        have h := hb_none.1
        rw [mem_ball, dist_pi_lt_iff (by linarith)] at h
        have hs := h s_last; rw [dist_eq_norm] at hs
        simpa [s_last, ← ha_split, neut] using hs
      have hzf_a : ‖z4f L b T0 stopped st none σs w a - ((pN n : ℝ) : ℂ)‖ < r_eff / 2 := by
        have h := hb_none.2
        rw [mem_ball, dist_pi_lt_iff (by linarith)] at h
        have hs := h s_last; rw [dist_eq_norm] at hs
        simpa [s_last, ← ha_split, neut] using hs
      have htf_a : tf (promAt T0 st) σs ov a = pN n := by
        obtain ⟨_, h0_all⟩ := shell_prefix_mn_of_isReg hL hb hprev hdropL
        obtain ⟨su, hsu, _⟩ := h0_all _ le_rfl
        rw [List.take_length, ← ha_split] at hsu
        have hprom := sub_promAt_of_prefix_mn_ge_two a T0 st su hsu fun k hk u' hu' => by
          rw [ha_split] at hk hu'
          obtain ⟨w', hw', hmn'⟩ := h0_all k hk.le; rw [hu'] at hw'; cases hw'; omega
        exact tvO_self hprom
      constructor
      · rw [htf_a, norm_sub_rev]; linarith
      · rw [z4f_eq_pa_of_eq_a, norm_sub_rev]; linarith
    | succ d ih =>
      intro j hj
      have hjm : j < m := by omega
      set v := a.take (j * L)
      have hv_reg : isRegOf L b T0 stopped v = true := hreg_a j hjm
      have hv_reg0 : v ∈ regRootsT0 L b T0 := ((isRegOf_stoppedFn_iff L b T0 W θ v).1 hv_reg).1
      have hv_len : v.length = j * L := by
        rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hjm.le)
      have hv_ne : v ≠ a := by
        intro h; have := congrArg List.length h; rw [hv_len, halen] at this; nlinarith
      have hv_nb : NotBelowOv ov v := by
        intro a' pa' h ⟨hav, hane⟩
        dsimp only [ov] at h; cases h; have := hav.length_le; rw [hv_len, halen] at this; nlinarith
      have htake_succ : a.take ((j + 1) * L) = v ++ (a.take ((j + 1) * L)).drop (j * L) := by
        have hle : j * L ≤ (j + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ j)
        conv_lhs => rw [← List.take_append_drop (j * L) (a.take ((j + 1) * L))]
        rw [List.take_take, min_eq_left hle]
      have hsL : ((a.take ((j + 1) * L)).drop (j * L)).length = L := by
        rw [List.length_drop, List.length_take, halen,
          min_eq_left (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hjm)),
          Nat.succ_mul, Nat.add_sub_cancel_left]
      let s_a : ShellIx n L := ⟨(a.take ((j + 1) * L)).drop (j * L), hsL⟩
      have hv_sa : v ++ s_a.1 = a.take ((j + 1) * L) := htake_succ.symm
      have hincomp : ∀ s : ShellIx n L, s ≠ s_a → ¬ (v ++ s.1 <+: a) ∧ ¬ (a <+: v ++ s.1) := by
        intro s hne_s
        have h1 : ¬ (v ++ s.1 <+: a) := by
          intro hpre
          apply hne_s; apply Subtype.ext
          have heq : v ++ s.1 = a.take ((j + 1) * L) := by
            have := prefix_take_eq hpre
            rw [List.length_append, hv_len, s.2] at this
            have hmul : j * L + L = (j + 1) * L := by ring
            rw [hmul] at this; exact this.symm
          rw [← hv_sa] at heq; exact List.append_cancel_left heq
        have h2 : ¬ (a <+: v ++ s.1) := by
          intro hpre
          have hlen := hpre.length_le
          rw [List.length_append, hv_len, s.2, halen] at hlen
          have hj1 : j + 1 = m := by nlinarith
          have heq : a = v ++ s.1 := hpre.eq_of_length (by
            rw [List.length_append, hv_len, s.2, halen, ← hj1]; ring)
          exact h1 (heq ▸ List.prefix_rfl)
        exact ⟨h1, h2⟩
      obtain ⟨ih0, ihz⟩ := ih (j + 1) (by omega)
      have hb_ov := hball ov (Or.inr rfl) v hv_reg hv_nb
        (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hv_ne)
      have hb_none := hball none (Or.inl rfl) v hv_reg (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      have hf0_ov : (tf (promAt T0 st) σs ov v : ℂ) =
          fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => (tf (promAt T0 st) σs ov (v ++ s.1) : ℂ))) := by
        rw [fullV_extV_eq L (fun s => (tf (promAt T0 st) σs ov (v ++ s) : ℂ))]
        exact tf_eq_fullV hK1r hL hb hLayout hv_reg0 hv_nb
          (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hv_ne) hov_dvd
      have hf0_none : (tf (promAt T0 st) σs none v : ℂ) =
          fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => (tf (promAt T0 st) σs none (v ++ s.1) : ℂ))) := by
        rw [fullV_extV_eq L (fun s => (tf (promAt T0 st) σs none (v ++ s) : ℂ))]
        exact tf_eq_fullV hK1r hL hb hLayout hv_reg0 (fun _ _ h => nomatch h)
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      have hf0_step : ‖(tf (promAt T0 st) σs ov v : ℂ) - (tf (promAt T0 st) σs none v : ℂ)‖ ≤
          dpow n ((1 - σ / 8) * (((d + 1) * L : ℕ) : ℝ)) := by
        rw [hf0_ov, hf0_none]
        have hlip := hpsi_lip _ (hsub_ball hb_ov.1) _ (hsub_ball hb_none.1)
        have hsum_single : ∑ s : ShellIx n L,
            ‖(tf (promAt T0 st) σs ov (v ++ s.1) : ℂ) - (tf (promAt T0 st) σs none (v ++ s.1) : ℂ)‖ =
            ‖(tf (promAt T0 st) σs ov (a.take ((j + 1) * L)) : ℂ) -
              (tf (promAt T0 st) σs none (a.take ((j + 1) * L)) : ℂ)‖ := by
          rw [Finset.sum_eq_single s_a]
          · rw [hv_sa]
          · intro s _ hsne
            obtain ⟨h1, h2⟩ := hincomp s hsne
            simp [ov, tf, tvO_eq_tv_of_incomp h1 h2]
          · intro h; exact absurd (Finset.mem_univ s_a) h
        rw [hsum_single] at hlip
        have hexp : (1 - σ / 8) * (((d + 1) * L : ℕ) : ℝ) =
            (1 - σ / 8) * (L : ℝ) + (1 - σ / 8) * ((d * L : ℕ) : ℝ) := by push_cast; ring
        rw [hexp, dpow_add]
        exact hlip.trans (mul_le_mul_of_nonneg_left ih0 (dpow_nonneg n _))
      have hzf_ov := z4f_eq_recur hL hv_reg (ov := ov) (st := st) (σs := σs) (w := w)
        (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hv_ne)
      have hzf_none := z4f_eq_recur hL hv_reg (ov := none) (st := st) (σs := σs) (w := w)
        (fun _ _ h => nomatch h)
      have hzf_sub : z4f L b T0 stopped st ov σs w v - z4f L b T0 stopped st none σs w v =
          (1 - w) * ((tf (promAt T0 st) σs ov v : ℂ) - (tf (promAt T0 st) σs none v : ℂ)) +
          w * (fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => z4f L b T0 stopped st ov σs w (v ++ s.1))) -
               fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => z4f L b T0 stopped st none σs w (v ++ s.1)))) := by
        rw [hzf_ov, hzf_none,
          fullV_extV_eq L (fun s => z4f L b T0 stopped st ov σs w (v ++ s)),
          fullV_extV_eq L (fun s => z4f L b T0 stopped st none σs w (v ++ s))]
        ring
      have h1w : ‖(1 : ℂ) - w‖ ≤ 3 := by
        calc ‖(1 : ℂ) - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
          _ = 1 + ‖w‖ := by simp
          _ ≤ 3 := by linarith
      have hlip_z := hpsi_lip _ (hsub_ball hb_ov.2) _ (hsub_ball hb_none.2)
      have hsum_z : ∑ s : ShellIx n L,
          ‖z4f L b T0 stopped st ov σs w (v ++ s.1) - z4f L b T0 stopped st none σs w (v ++ s.1)‖ =
          ‖z4f L b T0 stopped st ov σs w (a.take ((j + 1) * L)) -
            z4f L b T0 stopped st none σs w (a.take ((j + 1) * L))‖ := by
        rw [Finset.sum_eq_single s_a]
        · rw [hv_sa]
        · intro s _ hsne
          obtain ⟨h1, h2⟩ := hincomp s hsne
          simp [ov, z4f_eq_of_incomp_ov h1 h2]
        · intro h; exact absurd (Finset.mem_univ s_a) h
      rw [hsum_z] at hlip_z
      have hdp_mono : dpow n ((1 - σ / 8) * (((d + 1) * L : ℕ) : ℝ)) ≤
          dpow n ((1 - σ / 4) * (((d + 1) * L : ℕ) : ℝ)) :=
        dpow_antitone hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      have hexp4 : (1 - σ / 4) * (((d + 1) * L : ℕ) : ℝ) =
          (1 - σ / 4) * (L : ℝ) + (1 - σ / 4) * ((d * L : ℕ) : ℝ) := by push_cast; ring
      have hzf_step : ‖z4f L b T0 stopped st ov σs w v - z4f L b T0 stopped st none σs w v‖ ≤
          (1 + 3 * ((d + 1 : ℕ) : ℝ)) * dpow n ((1 - σ / 4) * (((d + 1) * L : ℕ) : ℝ)) := by
        rw [hzf_sub]
        have hterm1 : ‖(1 - w) * ((tf (promAt T0 st) σs ov v : ℂ) - (tf (promAt T0 st) σs none v : ℂ))‖ ≤
            3 * dpow n ((1 - σ / 4) * (((d + 1) * L : ℕ) : ℝ)) := by
          rw [norm_mul]
          exact mul_le_mul h1w (hf0_step.trans hdp_mono) (norm_nonneg _) (by norm_num)
        have hterm2 : ‖w * (fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => z4f L b T0 stopped st ov σs w (v ++ s.1))) -
              fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => z4f L b T0 stopped st none σs w (v ++ s.1))))‖ ≤
            (1 + 3 * (d : ℝ)) * dpow n ((1 - σ / 4) * (((d + 1) * L : ℕ) : ℝ)) := by
          rw [norm_mul, hexp4, dpow_add]
          calc ‖w‖ * ‖fullV (𝕜 := ℂ) L (extV _) - fullV (𝕜 := ℂ) L (extV _)‖
              ≤ (1 + τ) * (dpow n ((1 - σ / 8) * (L : ℝ)) *
                  ‖z4f L b T0 stopped st ov σs w (a.take ((j + 1) * L)) -
                    z4f L b T0 stopped st none σs w (a.take ((j + 1) * L))‖) :=
                  mul_le_mul hw hlip_z (norm_nonneg _) (by linarith)
            _ = ((1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ))) *
                  ‖z4f L b T0 stopped st ov σs w (a.take ((j + 1) * L)) -
                    z4f L b T0 stopped st none σs w (a.take ((j + 1) * L))‖ := by ring
            _ ≤ dpow n ((1 - σ / 4) * (L : ℝ)) *
                  ((1 + 3 * (d : ℝ)) * dpow n ((1 - σ / 4) * ((d * L : ℕ) : ℝ))) :=
                  mul_le_mul hτ_contr ihz (norm_nonneg _) (dpow_nonneg n _)
            _ = (1 + 3 * (d : ℝ)) * (dpow n ((1 - σ / 4) * (L : ℝ)) *
                  dpow n ((1 - σ / 4) * ((d * L : ℕ) : ℝ))) := by ring
        calc ‖_ + _‖ ≤ _ := norm_add_le _ _
          _ ≤ 3 * dpow n ((1 - σ / 4) * (((d + 1) * L : ℕ) : ℝ)) +
                (1 + 3 * (d : ℝ)) * dpow n ((1 - σ / 4) * (((d + 1) * L : ℕ) : ℝ)) :=
              add_le_add hterm1 hterm2
          _ = (1 + 3 * ((d + 1 : ℕ) : ℝ)) * dpow n ((1 - σ / 4) * (((d + 1) * L : ℕ) : ℝ)) := by
              push_cast; ring
      exact ⟨hf0_step, hzf_step⟩
  intro j hj
  exact key (m - j) j (by omega)

/-- Absorbed single-site switch-only propagation (`1 - 3σ/8` exponent, constant `C_sw1`). -/
private lemma prop_switch_first_abs (hd : 2 ≤ n + 1) (hK1r : IfK1OfReal n) (hLayout : IfLayoutPiecesOK n)
    {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) {σ r_eff τ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (hr : 0 < r_eff) (hr_le : r_eff ≤ 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hτ_contr : (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) ≤ dpow n ((1 - σ / 4) * (L : ℝ)))
    (hpsi_lip : ∀ x ∈ ball (neut n L) r_eff, ∀ y ∈ ball (neut n L) r_eff,
      ‖fullV (𝕜 := ℂ) L (extV x) - fullV (𝕜 := ℂ) L (extV y)‖ ≤
        dpow n ((1 - σ / 8) * (L : ℝ)) * ∑ s : ShellIx n L, ‖x s - y s‖) :
    ∃ C_sw1 : ℝ, 0 ≤ C_sw1 ∧
      ∀ {T0 : PTree n} {W θ : Pos n → ℝ} {st σs : Pos n → Bool} {a : Pos n} {w : ℂ},
        let stopped := stoppedFn L b T0 W θ
        let ov := some (a, pN n)
        ‖w‖ ≤ 1 + τ →
        Reach L (isRegOf L b T0 stopped) a →
        (∀ ov' : Option (Pos n × ℝ), (ov' = none ∨ ov' = ov) →
          ∀ v : Pos n, isRegOf L b T0 stopped v = true →
            NotBelowOv ov' v → (∀ a' pa', ov' = some (a', pa') → v ≠ a') →
            (fun s : ShellIx n L => (tf (promAt T0 st) σs ov' (v ++ s.1) : ℂ)) ∈ ball (neut n L) (r_eff / 2) ∧
            (fun s : ShellIx n L => z4f L b T0 stopped st ov' σs w (v ++ s.1)) ∈ ball (neut n L) (r_eff / 2)) →
        ∀ (m : ℕ), 1 ≤ m → a.length = m * L →
          (∀ j < m, isRegOf L b T0 stopped (a.take (j * L)) = true) →
          ∀ j ≤ m,
            ‖z4f L b T0 stopped st ov σs w (a.take (j * L)) -
                z4f L b T0 stopped st none σs w (a.take (j * L))‖ ≤
              C_sw1 * dpow n ((1 - 3 * σ / 8) * (((m - j) * L : ℕ) : ℝ)) := by
  obtain ⟨C_abs, hC_abs0, hC_abs⟩ := poly_dpow_absorb (n := n) hd (show 1 - 3 * σ / 8 < 1 - σ / 4 by linarith) 1
  refine ⟨3 * C_abs, by positivity, ?_⟩
  intro T0 W θ st σs a w stopped ov hw hreach hball m hm1 halen hreg_a j hj
  have h1 := (prop_switch_first hd hK1r hLayout hL hb hσ hσ1 hr hτ0 hτ1 hτ_contr hpsi_lip hw hreach hball hr_le
    m hm1 halen hreg_a j hj).2
  have hle_lin : 1 + 3 * ((m - j : ℕ) : ℝ) ≤ 3 * (1 + (((m - j) * L : ℕ) : ℝ)) ^ 1 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hmj0 : (0 : ℝ) ≤ ((m - j : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [pow_one, Nat.cast_mul]; nlinarith
  calc ‖z4f L b T0 stopped st ov σs w (a.take (j * L)) -
        z4f L b T0 stopped st none σs w (a.take (j * L))‖
      ≤ (1 + 3 * ((m - j : ℕ) : ℝ)) * dpow n ((1 - σ / 4) * (((m - j) * L : ℕ) : ℝ)) := h1
    _ ≤ 3 * ((1 + (((m - j) * L : ℕ) : ℝ)) ^ 1 * dpow n ((1 - σ / 4) * (((m - j) * L : ℕ) : ℝ))) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hle_lin (dpow_nonneg n _)
    _ ≤ 3 * (C_abs * dpow n ((1 - 3 * σ / 8) * (((m - j) * L : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hC_abs ((m - j) * L)) (by norm_num)
    _ = (3 * C_abs) * dpow n ((1 - 3 * σ / 8) * (((m - j) * L : ℕ) : ℝ)) := by ring

/-- Uniform `∇_q` bound at `ov = none` on a shell child `v ++ s.1 <+: q` of a regular root `v`. -/
private lemma nablaQ_none_shell_bound (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {σ r_eff C_z7 : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hr : 0 < r_eff) (hr_le : r_eff ≤ 2) (hCz7 : 0 ≤ C_z7)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ}
    {st σs : Pos n → Bool} {q v : Pos n} {s : ShellIx n L} {w : ℂ}
    (hq_leaf : q ∈ leaves (shortAt b T0 (stoppedFn L b T0 W θ)))
    (hv : isRegOf L b T0 (stoppedFn L b T0 W θ) v = true)
    (huq : v ++ s.1 <+: q)
    (hball : ∀ st' : Pos n → Bool,
      (fun u : ShellIx n L => (tf (promAt T0 st') σs none (v ++ u.1) : ℂ)) ∈ ball (neut n L) (r_eff / 2) ∧
      (fun u : ShellIx n L => z4f L b T0 (stoppedFn L b T0 W θ) st' none σs w (v ++ u.1)) ∈ ball (neut n L) (r_eff / 2))
    (hZ7 : ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → u <+: q →
      ‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0 W θ) st' none σs w u) st q‖ +
        ‖nablaQ (fun st' => (tf (promAt T0 st') σs none u : ℂ)) st q‖ ≤
          C_z7 * dpow n ((1 - σ / 2) * (unionLenFrom u [q] : ℝ))) :
    let stopped := stoppedFn L b T0 W θ
    let C_q : ℝ := max C_z7 (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b))
    ‖nablaQ (fun st' => z4f L b T0 stopped st' none σs w (v ++ s.1)) st q‖ ≤
      C_q * dpow n ((1 - σ / 2) * ((q.length - (v ++ s.1).length : ℕ) : ℝ)) ∧
    ‖nablaQ (fun st' => (tf (promAt T0 st') σs none (v ++ s.1) : ℂ)) st q‖ ≤
      C_q * dpow n ((1 - σ / 2) * ((q.length - (v ++ s.1).length : ℕ) : ℝ)) := by
  intro stopped C_q
  let st₁ := Function.update st q true
  let st₀ := Function.update st q false
  by_cases hreg_u : v ++ s.1 ∈ regRootsT0 L b T0
  · have hreach_u := isReached_shell_child hL hv s.2 hreg_u
    have hz := hZ7 (v ++ s.1) hreg_u hreach_u huq
    rw [unionLenFrom_singleton huq] at hz
    have hCz_le : C_z7 ≤ C_q := le_max_left _ _
    have hdp0 := dpow_nonneg n ((1 - σ / 2) * ((q.length - (v ++ s.1).length : ℕ) : ℝ))
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans
        (hz.trans (mul_le_mul_of_nonneg_right hCz_le hdp0)),
      (le_add_of_nonneg_left (norm_nonneg _)).trans
        (hz.trans (mul_le_mul_of_nonneg_right hCz_le hdp0))⟩
  · obtain ⟨⟨su0, hsu0, hmx0⟩, hsh_eq, _⟩ := actT_sub_eq_promAt_sub_of_last (st := st) hL hb hbal hv s.2 hreg_u
    have hsh_sub : (shortAt b T0 stopped).sub (v ++ s.1) = some su0 := hsh_eq.trans hsu0
    have hq_eq : v ++ s.1 ++ q.drop (v ++ s.1).length = q := by
      obtain ⟨t, rfl⟩ := huq; simp
    have hdrop_leaf : q.drop (v ++ s.1).length ∈ leaves su0 :=
      (mem_leaves_of_sub hsh_sub).1 (by rwa [hq_eq])
    have hlen_le : q.length - (v ++ s.1).length ≤ Blast L b := by
      have := length_le_mx_of_mem_leaves hdrop_leaf
      rw [List.length_drop] at this; omega
    have hb1 := hball st₁
    have hb0 := hball st₀
    have hdp_shift : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (Blast L b) *
        dpow n ((1 - σ / 2) * ((q.length - (v ++ s.1).length : ℕ) : ℝ)) := by
      simpa [dpow_zero] using dpow_shift_le (n := n) hd (α := 1 - σ / 2) (by linarith) (by linarith)
        (a := q.length - (v ++ s.1).length) (b := 0) (C := Blast L b) (by omega)
    have h2_le : 2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b) ≤ C_q := le_max_right _ _
    have hdp0 := dpow_nonneg n ((1 - σ / 2) * ((q.length - (v ++ s.1).length : ℕ) : ℝ))
    constructor
    · have h1 := hb1.2; rw [mem_ball, dist_pi_lt_iff (by linarith)] at h1
      have h0 := hb0.2; rw [mem_ball, dist_pi_lt_iff (by linarith)] at h0
      have hs1 := h1 s; rw [dist_eq_norm] at hs1
      have hs0 := h0 s; rw [dist_eq_norm] at hs0
      have htri : ‖z4f L b T0 stopped st₁ none σs w (v ++ s.1) -
          z4f L b T0 stopped st₀ none σs w (v ++ s.1)‖ ≤ 2 := by
        have := norm_sub_le (z4f L b T0 stopped st₁ none σs w (v ++ s.1) - neut n L s)
          (z4f L b T0 stopped st₀ none σs w (v ++ s.1) - neut n L s)
        have hsimp : (z4f L b T0 stopped st₁ none σs w (v ++ s.1) - neut n L s) -
            (z4f L b T0 stopped st₀ none σs w (v ++ s.1) - neut n L s) =
            z4f L b T0 stopped st₁ none σs w (v ++ s.1) -
              z4f L b T0 stopped st₀ none σs w (v ++ s.1) := by ring
        rw [hsimp] at this; linarith
      change ‖z4f L b T0 stopped st₁ none σs w (v ++ s.1) -
        z4f L b T0 stopped st₀ none σs w (v ++ s.1)‖ ≤ _
      calc _ ≤ 2 * 1 := by linarith
        _ ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ (Blast L b) *
              dpow n ((1 - σ / 2) * ((q.length - (v ++ s.1).length : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hdp_shift (by norm_num)
        _ = (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) *
              dpow n ((1 - σ / 2) * ((q.length - (v ++ s.1).length : ℕ) : ℝ)) := by ring
        _ ≤ C_q * dpow n ((1 - σ / 2) * ((q.length - (v ++ s.1).length : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right h2_le hdp0
    · have h1 := hb1.1; rw [mem_ball, dist_pi_lt_iff (by linarith)] at h1
      have h0 := hb0.1; rw [mem_ball, dist_pi_lt_iff (by linarith)] at h0
      have hs1 := h1 s; rw [dist_eq_norm] at hs1
      have hs0 := h0 s; rw [dist_eq_norm] at hs0
      have htri : ‖(tf (promAt T0 st₁) σs none (v ++ s.1) : ℂ) -
          (tf (promAt T0 st₀) σs none (v ++ s.1) : ℂ)‖ ≤ 2 := by
        have := norm_sub_le ((tf (promAt T0 st₁) σs none (v ++ s.1) : ℂ) - neut n L s)
          ((tf (promAt T0 st₀) σs none (v ++ s.1) : ℂ) - neut n L s)
        have hsimp : ((tf (promAt T0 st₁) σs none (v ++ s.1) : ℂ) - neut n L s) -
            ((tf (promAt T0 st₀) σs none (v ++ s.1) : ℂ) - neut n L s) =
            (tf (promAt T0 st₁) σs none (v ++ s.1) : ℂ) -
              (tf (promAt T0 st₀) σs none (v ++ s.1) : ℂ) := by ring
        rw [hsimp] at this; linarith
      change ‖(tf (promAt T0 st₁) σs none (v ++ s.1) : ℂ) -
        (tf (promAt T0 st₀) σs none (v ++ s.1) : ℂ)‖ ≤ _
      calc _ ≤ 2 * 1 := by linarith
        _ ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ (Blast L b) *
              dpow n ((1 - σ / 2) * ((q.length - (v ++ s.1).length : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hdp_shift (by norm_num)
        _ = (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) *
              dpow n ((1 - σ / 2) * ((q.length - (v ++ s.1).length : ℕ) : ℝ)) := by ring
        _ ≤ C_q * dpow n ((1 - σ / 2) * ((q.length - (v ++ s.1).length : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right h2_le hdp0

/-- Shell-child geometry along `a` and `q` at step `j < m` when `a.take (j * L) <+: q`. -/
private lemma switch_step_geom {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} {W θ : Pos n → ℝ} {a q : Pos n} {m j : ℕ}
    (hq_leaf : q ∈ leaves (shortAt b T0 (stoppedFn L b T0 W θ)))
    (halen : a.length = m * L) (hjm : j < m)
    (hv_reg : isRegOf L b T0 (stoppedFn L b T0 W θ) (a.take (j * L)) = true)
    (hvq : a.take (j * L) <+: q) :
    ∃ (s_a s_q : ShellIx n L),
      a.take (j * L) ++ s_a.1 = a.take ((j + 1) * L) ∧
      a.take (j * L) ++ s_q.1 = q.take ((j + 1) * L) ∧
      (j + 1) * L ≤ q.length ∧
      (∀ s : ShellIx n L, s ≠ s_a → ¬ (a.take (j * L) ++ s.1 <+: a) ∧ ¬ (a <+: a.take (j * L) ++ s.1)) ∧
      (∀ s : ShellIx n L, s ≠ s_q → ¬ (a.take (j * L) ++ s.1 <+: q)) := by
  have hv_len : (a.take (j * L)).length = j * L := by
    rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hjm.le)
  obtain ⟨_, sv', hsv', hmn_sv'⟩ := shortAt_prefix_mn_of_isReg hL hb hv_reg
  have hq_eq : a.take (j * L) ++ q.drop (a.take (j * L)).length = q := by
    obtain ⟨t, rfl⟩ := hvq; simp
  have hdrop_leaf : q.drop (a.take (j * L)).length ∈ leaves sv' :=
    (mem_leaves_of_sub hsv').1 (by rwa [hq_eq])
  have hq_ge : (j + 1) * L ≤ q.length := by
    have h1 := mn_le_length_of_mem_leaves sv' _ hdrop_leaf
    rw [List.length_drop, hv_len] at h1
    have := hvq.length_le; rw [hv_len] at this
    have hmul : (j + 1) * L = j * L + L := by ring
    omega
  have htake_a : a.take ((j + 1) * L) = a.take (j * L) ++ (a.take ((j + 1) * L)).drop (j * L) := by
    have hle : j * L ≤ (j + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ j)
    conv_lhs => rw [← List.take_append_drop (j * L) (a.take ((j + 1) * L))]
    rw [List.take_take, min_eq_left hle]
  have hsaL : ((a.take ((j + 1) * L)).drop (j * L)).length = L := by
    rw [List.length_drop, List.length_take, halen,
      min_eq_left (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hjm)),
      Nat.succ_mul, Nat.add_sub_cancel_left]
  have htake_q : q.take ((j + 1) * L) = a.take (j * L) ++ (q.take ((j + 1) * L)).drop (j * L) := by
    have hle : j * L ≤ (j + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ j)
    have h1 : q.take (j * L) = a.take (j * L) := by
      simpa [hv_len] using prefix_take_eq hvq
    conv_lhs => rw [← List.take_append_drop (j * L) (q.take ((j + 1) * L))]
    rw [List.take_take, min_eq_left hle, h1]
  have hsqL : ((q.take ((j + 1) * L)).drop (j * L)).length = L := by
    rw [List.length_drop, List.length_take, min_eq_left hq_ge,
      Nat.succ_mul, Nat.add_sub_cancel_left]
  refine ⟨⟨_, hsaL⟩, ⟨_, hsqL⟩, htake_a.symm, htake_q.symm, hq_ge, ?_, ?_⟩
  · intro s hne_s
    have h1 : ¬ (a.take (j * L) ++ s.1 <+: a) := by
      intro hpre
      apply hne_s; apply Subtype.ext
      have heq : a.take (j * L) ++ s.1 = a.take ((j + 1) * L) := by
        have := prefix_take_eq hpre
        rw [List.length_append, hv_len, s.2] at this
        have hmul : j * L + L = (j + 1) * L := by ring
        rw [hmul] at this; exact this.symm
      rw [htake_a] at heq; exact List.append_cancel_left heq
    have h2 : ¬ (a <+: a.take (j * L) ++ s.1) := by
      intro hpre
      have hlen := hpre.length_le
      rw [List.length_append, hv_len, s.2, halen] at hlen
      have hj1 : j + 1 = m := by nlinarith
      have heq : a = a.take (j * L) ++ s.1 := hpre.eq_of_length (by
        rw [List.length_append, hv_len, s.2, halen, ← hj1]; ring)
      exact h1 (heq ▸ List.prefix_rfl)
    exact ⟨h1, h2⟩
  · intro s hne_s hpre
    apply hne_s; apply Subtype.ext
    have heq : a.take (j * L) ++ s.1 = q.take ((j + 1) * L) := by
      have := prefix_take_eq hpre
      rw [List.length_append, hv_len, s.2] at this
      have hmul : j * L + L = (j + 1) * L := by ring
      rw [hmul] at this; exact this.symm
    rw [htake_q] at heq; exact List.append_cancel_left heq

/-- Mixed switch-and-terminal propagation for the base forecast `f⁰` along `[] → a` (`1 - 3σ/4`). -/
private lemma prop_switch_mixed_f0 (hd : 2 ≤ n + 1) (hK1r : IfK1OfReal n) (hLayout : IfLayoutPiecesOK n)
    {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) {σ r_eff M τ C_z7 : ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) (hr : 0 < r_eff) (hr_le : r_eff ≤ 2)
    (hM0 : 0 ≤ M) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hCz7 : 0 ≤ C_z7)
    (hτ_contr : (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) ≤ dpow n ((1 - σ / 4) * (L : ℝ)))
    (hpsi_diff : DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))
      (ball (neut n L) r_eff))
    (hpsi_lip : ∀ x ∈ ball (neut n L) r_eff, ∀ y ∈ ball (neut n L) r_eff,
      ‖fullV (𝕜 := ℂ) L (extV x) - fullV (𝕜 := ℂ) L (extV y)‖ ≤
        dpow n ((1 - σ / 8) * (L : ℝ)) * ∑ s : ShellIx n L, ‖x s - y s‖)
    (hpsi_D2 : ∀ x ∈ ball (neut n L) r_eff,
      ‖iteratedFDeriv ℂ 2 (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x)) x‖ ≤ M) :
    ∃ C_0abs : ℝ, 0 ≤ C_0abs ∧
      ∀ {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ}
        {st σs : Pos n → Bool} {a q : Pos n} {w : ℂ},
        let stopped := stoppedFn L b T0 W θ
        let ov := some (a, pN n)
        ‖w‖ ≤ 1 + τ →
        q ∈ leaves (shortAt b T0 stopped) →
        Reach L (isRegOf L b T0 stopped) a →
        (∀ st' : Pos n → Bool, ∀ ov' : Option (Pos n × ℝ), (ov' = none ∨ ov' = ov) →
          ∀ v : Pos n, isRegOf L b T0 stopped v = true →
            NotBelowOv ov' v → (∀ a' pa', ov' = some (a', pa') → v ≠ a') →
            (fun s : ShellIx n L => (tf (promAt T0 st') σs ov' (v ++ s.1) : ℂ)) ∈ ball (neut n L) (r_eff / 2) ∧
            (fun s : ShellIx n L => z4f L b T0 stopped st' ov' σs w (v ++ s.1)) ∈ ball (neut n L) (r_eff / 2)) →
        (∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → u <+: q →
          ‖nablaQ (fun st' => z4f L b T0 stopped st' none σs w u) st q‖ +
            ‖nablaQ (fun st' => (tf (promAt T0 st') σs none u : ℂ)) st q‖ ≤
              C_z7 * dpow n ((1 - σ / 2) * (unionLenFrom u [q] : ℝ))) →
        ∀ (m : ℕ), 1 ≤ m → a.length = m * L →
          (∀ j < m, isRegOf L b T0 stopped (a.take (j * L)) = true) →
          ∀ j ≤ m, a.take (j * L) <+: q →
            ‖nablaQ (fun st' => (tf (promAt T0 st') σs ov (a.take (j * L)) : ℂ) -
                (tf (promAt T0 st') σs none (a.take (j * L)) : ℂ)) st q‖ ≤
              C_0abs * dpow n ((1 - 3 * σ / 4) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) := by
  obtain ⟨C_abs0, hC_abs0_0, hC_abs0⟩ :=
    poly_dpow_absorb (n := n) hd (show 1 - 3 * σ / 4 < 1 - σ / 2 by linarith) 1
  let C_q : ℝ := max C_z7 (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b))
  have hCq0 : 0 ≤ C_q := le_trans hCz7 (le_max_left _ _)
  let B₀ : ℝ := 2 * M * C_q * ((n + 1 : ℕ) : ℝ) ^ (2 * L)
  have hB₀0 : 0 ≤ B₀ := by positivity
  let C_0abs : ℝ := (C_q + B₀) * C_abs0
  refine ⟨C_0abs, by positivity, ?_⟩
  intro T0 hbal W θ st σs a q w stopped ov hw hq_leaf hreach hball hZ7 m hm1 halen hreg_a
  have hsub_ball : ball (neut n L) (r_eff / 2) ⊆ ball (neut n L) r_eff := ball_subset_ball (by linarith)
  have hD1 : ∀ u ∈ ball (neut n L) r_eff, ∀ v : ShellIx n L → ℂ,
      ‖fderiv ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x)) u v‖ ≤
        dpow n ((1 - σ / 8) * (L : ℝ)) * ∑ s : ShellIx n L, ‖v s‖ :=
    fun u hu v => fderiv_le_of_l1_lip hpsi_diff hpsi_lip hu v
  have hov_dvd : ∀ a' pa', ov = some (a', pa') → L ∣ a'.length := fun a' pa' h => by
    dsimp only [ov] at h; cases h; exact ⟨m, by rw [halen, mul_comm]⟩
  let st₁ := Function.update st q true
  let st₀ := Function.update st q false
  have htf_a_const : ∀ st' : Pos n → Bool, tf (promAt T0 st') σs ov a = pN n := by
    intro st'
    have hprev := hreg_a (m - 1) (by omega)
    have ha_split : a = a.take ((m - 1) * L) ++ a.drop ((m - 1) * L) := (List.take_append_drop _ a).symm
    have hdropL : (a.drop ((m - 1) * L)).length = L := by
      rw [List.length_drop, halen]
      cases m with | zero => omega | succ m' => simp [Nat.add_mul]
    obtain ⟨_, h0_all⟩ := shell_prefix_mn_of_isReg hL hb hprev hdropL
    obtain ⟨su, hsu, _⟩ := h0_all _ le_rfl
    rw [List.take_length, ← ha_split] at hsu
    have hprom := sub_promAt_of_prefix_mn_ge_two a T0 st' su hsu fun k hk u' hu' => by
      rw [ha_split] at hk hu'
      obtain ⟨w', hw', hmn'⟩ := h0_all k hk.le; rw [hu'] at hw'; cases hw'; omega
    exact tvO_self hprom
  have key0 : ∀ d j : ℕ, j + d = m → a.take (j * L) <+: q →
      ‖nablaQ (fun st' => (tf (promAt T0 st') σs ov (a.take (j * L)) : ℂ) -
          (tf (promAt T0 st') σs none (a.take (j * L)) : ℂ)) st q‖ ≤
        (C_q + (d : ℝ) * B₀) *
          dpow n ((1 - σ / 2) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) := by
    intro d
    induction d with
    | zero =>
      intro j hj hvq
      have hjm : j = m := by omega
      rw [hjm] at hvq ⊢
      have ha_eq : a.take (m * L) = a := by rw [← halen, List.take_length]
      rw [ha_eq] at hvq ⊢
      simp only [Nat.cast_zero, zero_mul, add_zero, unionLenFrom_self_left]
      have hprev := hreg_a (m - 1) (by omega)
      have ha_split : a = a.take ((m - 1) * L) ++ a.drop ((m - 1) * L) := (List.take_append_drop _ a).symm
      have hdropL : (a.drop ((m - 1) * L)).length = L := by
        rw [List.length_drop, halen]
        cases m with | zero => omega | succ m' => simp [Nat.add_mul]
      let s_last : ShellIx n L := ⟨a.drop ((m - 1) * L), hdropL⟩
      have hq_a := (nablaQ_none_shell_bound hd hL hb hσ hσ1 hr hr_le hCz7 hbal hq_leaf hprev
        (s := s_last) (by simpa [s_last, ← ha_split] using hvq)
        (fun st' => hball st' none (Or.inl rfl) _ hprev (fun _ _ h => nomatch h) (fun _ _ h => nomatch h))
        hZ7).2
      simp only [s_last, ← ha_split] at hq_a
      have hnab : nablaQ (fun st' => (tf (promAt T0 st') σs ov a : ℂ) -
          (tf (promAt T0 st') σs none a : ℂ)) st q =
          -nablaQ (fun st' => (tf (promAt T0 st') σs none a : ℂ)) st q := by
        dsimp only [nablaQ]; rw [htf_a_const, htf_a_const]; ring
      rw [hnab, norm_neg]
      exact hq_a
    | succ d ih =>
      intro j hj hvq
      have hjm : j < m := by omega
      let v := a.take (j * L)
      have hv_reg : isRegOf L b T0 stopped v = true := hreg_a j hjm
      have hv_reg0 : v ∈ regRootsT0 L b T0 := ((isRegOf_stoppedFn_iff L b T0 W θ v).1 hv_reg).1
      have hv_len : v.length = j * L := by
        rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hjm.le)
      have hv_ne : v ≠ a := by
        intro h; have := congrArg List.length h; rw [hv_len, halen] at this; nlinarith
      have hv_nb : NotBelowOv ov v := by
        intro a' pa' h ⟨hav, _⟩
        dsimp only [ov] at h; cases h; have := hav.length_le; rw [hv_len, halen] at this; nlinarith
      obtain ⟨s_a, s_q, hv_sa, hv_sq, hq_ge, hincomp_a, hnotpre_q⟩ :=
        switch_step_geom hL hb hq_leaf halen hjm hv_reg hvq
      let x₁ : ShellIx n L → ℂ := fun s => (tf (promAt T0 st₁) σs ov (v ++ s.1) : ℂ)
      let y₁ : ShellIx n L → ℂ := fun s => (tf (promAt T0 st₁) σs none (v ++ s.1) : ℂ)
      let x₀ : ShellIx n L → ℂ := fun s => (tf (promAt T0 st₀) σs ov (v ++ s.1) : ℂ)
      let y₀ : ShellIx n L → ℂ := fun s => (tf (promAt T0 st₀) σs none (v ++ s.1) : ℂ)
      have hx1_eq : (tf (promAt T0 st₁) σs ov v : ℂ) = fullV (𝕜 := ℂ) L (extV x₁) := by
        rw [fullV_extV_eq L (fun s => (tf (promAt T0 st₁) σs ov (v ++ s) : ℂ))]
        exact tf_eq_fullV hK1r hL hb hLayout hv_reg0 hv_nb
          (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hv_ne) hov_dvd
      have hy1_eq : (tf (promAt T0 st₁) σs none v : ℂ) = fullV (𝕜 := ℂ) L (extV y₁) := by
        rw [fullV_extV_eq L (fun s => (tf (promAt T0 st₁) σs none (v ++ s) : ℂ))]
        exact tf_eq_fullV hK1r hL hb hLayout hv_reg0 (fun _ _ h => nomatch h)
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      have hx0_eq : (tf (promAt T0 st₀) σs ov v : ℂ) = fullV (𝕜 := ℂ) L (extV x₀) := by
        rw [fullV_extV_eq L (fun s => (tf (promAt T0 st₀) σs ov (v ++ s) : ℂ))]
        exact tf_eq_fullV hK1r hL hb hLayout hv_reg0 hv_nb
          (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hv_ne) hov_dvd
      have hy0_eq : (tf (promAt T0 st₀) σs none v : ℂ) = fullV (𝕜 := ℂ) L (extV y₀) := by
        rw [fullV_extV_eq L (fun s => (tf (promAt T0 st₀) σs none (v ++ s) : ℂ))]
        exact tf_eq_fullV hK1r hL hb hLayout hv_reg0 (fun _ _ h => nomatch h)
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      have hb_x1 := (hball st₁ ov (Or.inr rfl) v hv_reg hv_nb
        (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hv_ne)).1
      have hb_y1 := (hball st₁ none (Or.inl rfl) v hv_reg
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)).1
      have hb_x0 := (hball st₀ ov (Or.inr rfl) v hv_reg hv_nb
        (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hv_ne)).1
      have hb_y0 := (hball st₀ none (Or.inl rfl) v hv_reg
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)).1
      have hc2 := c2_mixed_diff_bound hM0 hpsi_diff hD1 hpsi_D2
        (hsub_ball hb_x1) (hsub_ball hb_x0) (hsub_ball hb_y1) (hsub_ball hb_y0)
      have hincomp_eq : ∀ s : ShellIx n L, s ≠ s_a → x₁ s = y₁ s ∧ x₀ s = y₀ s := by
        intro s hsa
        obtain ⟨h1, h2⟩ := hincomp_a s hsa
        exact ⟨congrArg Complex.ofReal (tvO_eq_tv_of_incomp h1 h2),
          congrArg Complex.ofReal (tvO_eq_tv_of_incomp h1 h2)⟩
      have hterm1 : dpow n ((1 - σ / 8) * (L : ℝ)) *
          ∑ s : ShellIx n L, ‖(x₁ s - y₁ s) - (x₀ s - y₀ s)‖ ≤
          (C_q + (d : ℝ) * B₀) * dpow n ((1 - σ / 2) * (unionLenFrom v [a, q] : ℝ)) := by
        by_cases hsqa : s_a = s_q
        · have hsum_s : ∑ s : ShellIx n L, ‖(x₁ s - y₁ s) - (x₀ s - y₀ s)‖ =
              ‖(x₁ s_a - y₁ s_a) - (x₀ s_a - y₀ s_a)‖ := by
            rw [Finset.sum_eq_single s_a]
            · intro s _ hsne
              obtain ⟨he1, he0⟩ := hincomp_eq s hsne
              rw [he1, he0, sub_self, sub_self, sub_self, norm_zero]
            · intro h; exact absurd (Finset.mem_univ s_a) h
          rw [hsum_s]
          have hq_succ : a.take ((j + 1) * L) <+: q := by
            rw [← hv_sa, hsqa, hv_sq]; exact List.take_prefix _ _
          have hih := ih (j + 1) (by omega) hq_succ
          have hstep_u : unionLenFrom v [a, q] = L + unionLenFrom (a.take ((j + 1) * L)) [a, q] := by
            have := unionLenFrom_step (v := v) (s := s_a.1) (a := a) (q := q)
              (by rw [hv_sa]; exact List.take_prefix _ _)
              (by rw [hv_sa]; exact hq_succ)
            rw [s_a.2, hv_sa] at this; exact this
          have hdp_step : dpow n ((1 - σ / 8) * (L : ℝ)) ≤ dpow n ((1 - σ / 2) * (L : ℝ)) :=
            dpow_antitone hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
          have hdp_add : dpow n ((1 - σ / 2) * (L : ℝ)) *
              dpow n ((1 - σ / 2) * (unionLenFrom (a.take ((j + 1) * L)) [a, q] : ℝ)) =
              dpow n ((1 - σ / 2) * (unionLenFrom v [a, q] : ℝ)) := by
            rw [← dpow_add, hstep_u]; congr 1; push_cast; ring
          have hnorm_eq : ‖(x₁ s_a - y₁ s_a) - (x₀ s_a - y₀ s_a)‖ =
              ‖nablaQ (fun st' => (tf (promAt T0 st') σs ov (a.take ((j + 1) * L)) : ℂ) -
                (tf (promAt T0 st') σs none (a.take ((j + 1) * L)) : ℂ)) st q‖ := by
            dsimp only [x₁, y₁, x₀, y₀, nablaQ, st₁, st₀]; rw [hv_sa]
          rw [hnorm_eq]
          calc dpow n ((1 - σ / 8) * (L : ℝ)) * _
              ≤ dpow n ((1 - σ / 2) * (L : ℝ)) *
                  ((C_q + (d : ℝ) * B₀) * dpow n ((1 - σ / 2) * (unionLenFrom (a.take ((j + 1) * L)) [a, q] : ℝ))) :=
                  mul_le_mul hdp_step hih (norm_nonneg _) (dpow_nonneg n _)
            _ = (C_q + (d : ℝ) * B₀) * (dpow n ((1 - σ / 2) * (L : ℝ)) *
                  dpow n ((1 - σ / 2) * (unionLenFrom (a.take ((j + 1) * L)) [a, q] : ℝ))) := by ring
            _ = (C_q + (d : ℝ) * B₀) * dpow n ((1 - σ / 2) * (unionLenFrom v [a, q] : ℝ)) := by rw [hdp_add]
        · have hsum_zero : ∑ s : ShellIx n L, ‖(x₁ s - y₁ s) - (x₀ s - y₀ s)‖ = 0 := by
            refine Finset.sum_eq_zero fun s _ => ?_
            by_cases hsa : s = s_a
            · rw [hsa]
              have hnq := hnotpre_q s_a hsqa
              have heq_ov := (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) hv_reg s_a.2 hv_nb
                (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hv_ne) hov_dvd hnq).2
              have heq_none := (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := none) hv_reg s_a.2
                (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) hnq).2
              have : (x₁ s_a - y₁ s_a) - (x₀ s_a - y₀ s_a) = 0 := by
                dsimp only [x₁, y₁, x₀, y₀, st₁, st₀]; rw [heq_ov, heq_none]; ring
              rw [this, norm_zero]
            · obtain ⟨he1, he0⟩ := hincomp_eq s hsa
              rw [he1, he0, sub_self, sub_self, sub_self, norm_zero]
          rw [hsum_zero, mul_zero]
          exact mul_nonneg (by positivity) (dpow_nonneg n _)
      have hx0y0 : ‖x₀ - y₀‖ ≤ dpow n ((1 - σ / 8) * (((m - (j + 1)) * L : ℕ) : ℝ)) := by
        rw [pi_norm_le_iff_of_nonneg (dpow_nonneg n _)]
        intro s
        by_cases hsa : s = s_a
        · rw [hsa]
          have hsw := (prop_switch_first hd hK1r hLayout hL hb hσ hσ1 hr hτ0 hτ1 hτ_contr hpsi_lip
            hw hreach (hball st₀) hr_le m hm1 halen hreg_a (j + 1) (by omega)).1
          dsimp only [Pi.sub_apply, x₀, y₀]; rw [hv_sa]; exact hsw
        · have he0 := (hincomp_eq s hsa).2
          dsimp only [Pi.sub_apply]; rw [he0, sub_self, norm_zero]; exact dpow_nonneg n _
      have hx1y1 : ‖x₁ - y₁‖ ≤ dpow n ((1 - σ / 8) * (((m - (j + 1)) * L : ℕ) : ℝ)) := by
        rw [pi_norm_le_iff_of_nonneg (dpow_nonneg n _)]
        intro s
        by_cases hsa : s = s_a
        · rw [hsa]
          have hsw := (prop_switch_first hd hK1r hLayout hL hb hσ hσ1 hr hτ0 hτ1 hτ_contr hpsi_lip
            hw hreach (hball st₁) hr_le m hm1 halen hreg_a (j + 1) (by omega)).1
          dsimp only [Pi.sub_apply, x₁, y₁]; rw [hv_sa]; exact hsw
        · have he1 := (hincomp_eq s hsa).1
          dsimp only [Pi.sub_apply]; rw [he1, sub_self, norm_zero]; exact dpow_nonneg n _
      have hy1y0 : ‖y₁ - y₀‖ ≤ C_q * dpow n ((1 - σ / 2) * ((q.length - (j + 1) * L : ℕ) : ℝ)) := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCq0 (dpow_nonneg n _))]
        intro s
        by_cases hsq : s = s_q
        · rw [hsq]
          have h := (nablaQ_none_shell_bound hd hL hb hσ hσ1 hr hr_le hCz7 hbal hq_leaf hv_reg
            (s := s_q) (by rw [hv_sq]; exact List.take_prefix _ _)
            (fun st' => hball st' none (Or.inl rfl) v hv_reg (fun _ _ h => nomatch h) (fun _ _ h => nomatch h))
            hZ7).2
          have hlen_sq : (v ++ s_q.1).length = (j + 1) * L := by
            rw [List.length_append, hv_len, s_q.2]; ring
          rw [hlen_sq] at h
          exact h
        · have heq := (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := none) hv_reg s.2
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (hnotpre_q s hsq)).2
          dsimp only [Pi.sub_apply, y₁, y₀, st₁, st₀]; rw [heq, sub_self, norm_zero]
          exact mul_nonneg hCq0 (dpow_nonneg n _)
      have hterm2 : M * (‖x₀ - y₀‖ + ‖x₁ - y₁‖) * ‖y₁ - y₀‖ ≤
          B₀ * dpow n ((1 - σ / 2) * (unionLenFrom v [a, q] : ℝ)) := by
        have hlen_a : (m - (j + 1)) * L = a.length - (j + 1) * L := by rw [halen, Nat.sub_mul]
        have hdp_a : dpow n ((1 - σ / 8) * (((m - (j + 1)) * L : ℕ) : ℝ)) ≤
            dpow n ((1 - σ / 2) * ((a.length - (j + 1) * L : ℕ) : ℝ)) := by
          rw [hlen_a]
          exact dpow_antitone hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        have hsum_le : unionLenFrom v [a, q] ≤
            ((a.length - (j + 1) * L) + (q.length - (j + 1) * L)) + 2 * L := by
          have h1 := unionLenFrom_le_sum v a q
          rw [hv_len] at h1
          have ha_ge : (j + 1) * L ≤ a.length := by
            rw [halen]; exact Nat.mul_le_mul_right L (Nat.succ_le_of_lt hjm)
          have hmul : (j + 1) * L = j * L + L := by ring
          omega
        have hshift := dpow_shift_le (n := n) hd (α := 1 - σ / 2) (by linarith) (by linarith) hsum_le
        have hprod_dp : dpow n ((1 - σ / 2) * ((a.length - (j + 1) * L : ℕ) : ℝ)) *
            dpow n ((1 - σ / 2) * ((q.length - (j + 1) * L : ℕ) : ℝ)) ≤
            ((n + 1 : ℕ) : ℝ) ^ (2 * L) * dpow n ((1 - σ / 2) * (unionLenFrom v [a, q] : ℝ)) := by
          rw [← dpow_add]
          have heq : (1 - σ / 2) * ((a.length - (j + 1) * L : ℕ) : ℝ) +
              (1 - σ / 2) * ((q.length - (j + 1) * L : ℕ) : ℝ) =
              (1 - σ / 2) * (((a.length - (j + 1) * L) + (q.length - (j + 1) * L) : ℕ) : ℝ) := by
            push_cast; ring
          rw [heq]; exact hshift
        calc M * (‖x₀ - y₀‖ + ‖x₁ - y₁‖) * ‖y₁ - y₀‖
            ≤ M * (2 * dpow n ((1 - σ / 2) * ((a.length - (j + 1) * L : ℕ) : ℝ))) *
                (C_q * dpow n ((1 - σ / 2) * ((q.length - (j + 1) * L : ℕ) : ℝ))) := by
                have hsum2 : ‖x₀ - y₀‖ + ‖x₁ - y₁‖ ≤
                    2 * dpow n ((1 - σ / 2) * ((a.length - (j + 1) * L : ℕ) : ℝ)) := by linarith
                refine mul_le_mul (mul_le_mul_of_nonneg_left hsum2 hM0) hy1y0 (norm_nonneg _)
                  (mul_nonneg hM0 (mul_nonneg (by norm_num) (dpow_nonneg n _)))
          _ = (2 * M * C_q) * (dpow n ((1 - σ / 2) * ((a.length - (j + 1) * L : ℕ) : ℝ)) *
                dpow n ((1 - σ / 2) * ((q.length - (j + 1) * L : ℕ) : ℝ))) := by ring
          _ ≤ (2 * M * C_q) * (((n + 1 : ℕ) : ℝ) ^ (2 * L) *
                dpow n ((1 - σ / 2) * (unionLenFrom v [a, q] : ℝ))) :=
                mul_le_mul_of_nonneg_left hprod_dp (by positivity)
          _ = B₀ * dpow n ((1 - σ / 2) * (unionLenFrom v [a, q] : ℝ)) := by dsimp [B₀]; ring
      change ‖((tf (promAt T0 st₁) σs ov v : ℂ) - (tf (promAt T0 st₁) σs none v : ℂ)) -
        ((tf (promAt T0 st₀) σs ov v : ℂ) - (tf (promAt T0 st₀) σs none v : ℂ))‖ ≤ _
      rw [hx1_eq, hy1_eq, hx0_eq, hy0_eq]
      calc ‖(fullV (𝕜 := ℂ) L (extV x₁) - fullV (𝕜 := ℂ) L (extV y₁)) -
            (fullV (𝕜 := ℂ) L (extV x₀) - fullV (𝕜 := ℂ) L (extV y₀))‖
          ≤ _ := hc2
        _ ≤ (C_q + (d : ℝ) * B₀) * dpow n ((1 - σ / 2) * (unionLenFrom v [a, q] : ℝ)) +
              B₀ * dpow n ((1 - σ / 2) * (unionLenFrom v [a, q] : ℝ)) := add_le_add hterm1 hterm2
        _ = (C_q + ((d + 1 : ℕ) : ℝ) * B₀) *
              dpow n ((1 - σ / 2) * (unionLenFrom v [a, q] : ℝ)) := by push_cast; ring
  intro j hj hvq
  have hraw := key0 (m - j) j (by omega) hvq
  have hge : m - j ≤ unionLenFrom (a.take (j * L)) [a, q] := by
    have h1 := unionLenFrom_ge_left (a.take (j * L)) a q
    have h2 : (a.take (j * L)).length = j * L := by
      rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hj)
    rw [h2, halen] at h1
    have h3 : m - j ≤ (m - j) * L := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.sub_mul] at h3; omega
  have hlin : C_q + ((m - j : ℕ) : ℝ) * B₀ ≤
      (C_q + B₀) * (1 + (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) ^ 1 := by
    have hgeR : ((m - j : ℕ) : ℝ) ≤ (unionLenFrom (a.take (j * L)) [a, q] : ℝ) := by exact_mod_cast hge
    rw [pow_one]; nlinarith
  calc _ ≤ (C_q + ((m - j : ℕ) : ℝ) * B₀) *
            dpow n ((1 - σ / 2) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) := hraw
    _ ≤ ((C_q + B₀) * (1 + (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) ^ 1) *
          dpow n ((1 - σ / 2) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) :=
          mul_le_mul_of_nonneg_right hlin (dpow_nonneg n _)
    _ = (C_q + B₀) * ((1 + (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) ^ 1 *
          dpow n ((1 - σ / 2) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ))) := by ring
    _ ≤ (C_q + B₀) * (C_abs0 *
          dpow n ((1 - 3 * σ / 4) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ))) :=
          mul_le_mul_of_nonneg_left (hC_abs0 _) (by positivity)
    _ = C_0abs * dpow n ((1 - 3 * σ / 4) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) := by
          dsimp [C_0abs]; ring

/-- Mixed switch-and-terminal propagation along the reached chain `[] → a` (`shortening.md:97`). -/
private lemma prop_switch_mixed (hd : 2 ≤ n + 1) (hK1r : IfK1OfReal n) (hLayout : IfLayoutPiecesOK n)
    {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) {σ r_eff M τ C_z7 : ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) (hr : 0 < r_eff) (hr_le : r_eff ≤ 2)
    (hM0 : 0 ≤ M) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hCz7 : 0 ≤ C_z7)
    (hτ_contr : (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) ≤ dpow n ((1 - σ / 4) * (L : ℝ)))
    (hpsi_diff : DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))
      (ball (neut n L) r_eff))
    (hpsi_lip : ∀ x ∈ ball (neut n L) r_eff, ∀ y ∈ ball (neut n L) r_eff,
      ‖fullV (𝕜 := ℂ) L (extV x) - fullV (𝕜 := ℂ) L (extV y)‖ ≤
        dpow n ((1 - σ / 8) * (L : ℝ)) * ∑ s : ShellIx n L, ‖x s - y s‖)
    (hpsi_D2 : ∀ x ∈ ball (neut n L) r_eff,
      ‖iteratedFDeriv ℂ 2 (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x)) x‖ ≤ M) :
    ∃ C_sw2 : ℝ, 0 ≤ C_sw2 ∧
      ∀ {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ}
        {st σs : Pos n → Bool} {a q : Pos n} {w : ℂ},
        let stopped := stoppedFn L b T0 W θ
        let ov := some (a, pN n)
        ‖w‖ ≤ 1 + τ →
        q ∈ leaves (shortAt b T0 stopped) →
        Reach L (isRegOf L b T0 stopped) a →
        (∀ st' : Pos n → Bool, ∀ ov' : Option (Pos n × ℝ), (ov' = none ∨ ov' = ov) →
          ∀ v : Pos n, isRegOf L b T0 stopped v = true →
            NotBelowOv ov' v → (∀ a' pa', ov' = some (a', pa') → v ≠ a') →
            (fun s : ShellIx n L => (tf (promAt T0 st') σs ov' (v ++ s.1) : ℂ)) ∈ ball (neut n L) (r_eff / 2) ∧
            (fun s : ShellIx n L => z4f L b T0 stopped st' ov' σs w (v ++ s.1)) ∈ ball (neut n L) (r_eff / 2)) →
        (∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → u <+: q →
          ‖nablaQ (fun st' => z4f L b T0 stopped st' none σs w u) st q‖ +
            ‖nablaQ (fun st' => (tf (promAt T0 st') σs none u : ℂ)) st q‖ ≤
              C_z7 * dpow n ((1 - σ / 2) * (unionLenFrom u [q] : ℝ))) →
        ∀ (m : ℕ), 1 ≤ m → a.length = m * L →
          (∀ j < m, isRegOf L b T0 stopped (a.take (j * L)) = true) →
          ∀ j ≤ m, a.take (j * L) <+: q →
            ‖nablaQ (fun st' => z4f L b T0 stopped st' ov σs w (a.take (j * L)) -
                z4f L b T0 stopped st' none σs w (a.take (j * L))) st q‖ ≤
              C_sw2 * dpow n ((1 - σ) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) := by
  obtain ⟨C_sw1, hC_sw1_0, hsw1⟩ :=
    prop_switch_first_abs hd hK1r hLayout hL hb hσ hσ1 hr hr_le hτ0 hτ1 hτ_contr hpsi_lip
  obtain ⟨C_0abs, hC0abs0, hf0_mix⟩ :=
    prop_switch_mixed_f0 hd hK1r hLayout hL hb hσ hσ1 hr hr_le hM0 hτ0 hτ1 hCz7 hτ_contr
      hpsi_diff hpsi_lip hpsi_D2
  obtain ⟨C_abs1, hC_abs1_0, hC_abs1⟩ :=
    poly_dpow_absorb (n := n) hd (show 1 - σ < 1 - 3 * σ / 4 by linarith) 1
  let C_q : ℝ := max C_z7 (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b))
  have hCq0 : 0 ≤ C_q := le_trans hCz7 (le_max_left _ _)
  let B₁ : ℝ := 3 * C_0abs + 4 * M * C_sw1 * C_q * ((n + 1 : ℕ) : ℝ) ^ (2 * L)
  have hB₁0 : 0 ≤ B₁ := by positivity
  let C_sw2 : ℝ := (C_q + B₁) * C_abs1
  refine ⟨C_sw2, by positivity, ?_⟩
  intro T0 hbal W θ st σs a q w stopped ov hw hq_leaf hreach hball hZ7 m hm1 halen hreg_a
  have hsub_ball : ball (neut n L) (r_eff / 2) ⊆ ball (neut n L) r_eff := ball_subset_ball (by linarith)
  have hD1 : ∀ u ∈ ball (neut n L) r_eff, ∀ v : ShellIx n L → ℂ,
      ‖fderiv ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x)) u v‖ ≤
        dpow n ((1 - σ / 8) * (L : ℝ)) * ∑ s : ShellIx n L, ‖v s‖ :=
    fun u hu v => fderiv_le_of_l1_lip hpsi_diff hpsi_lip hu v
  have hov_dvd : ∀ a' pa', ov = some (a', pa') → L ∣ a'.length := fun a' pa' h => by
    dsimp only [ov] at h; cases h; exact ⟨m, by rw [halen, mul_comm]⟩
  let st₁ := Function.update st q true
  let st₀ := Function.update st q false
  have key1 : ∀ d j : ℕ, j + d = m → a.take (j * L) <+: q →
      ‖nablaQ (fun st' => z4f L b T0 stopped st' ov σs w (a.take (j * L)) -
          z4f L b T0 stopped st' none σs w (a.take (j * L))) st q‖ ≤
        (C_q + (d : ℝ) * B₁) *
          dpow n ((1 - 3 * σ / 4) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) := by
    intro d
    induction d with
    | zero =>
      intro j hj hvq
      have hjm : j = m := by omega
      rw [hjm] at hvq ⊢
      have ha_eq : a.take (m * L) = a := by rw [← halen, List.take_length]
      rw [ha_eq] at hvq ⊢
      simp only [Nat.cast_zero, zero_mul, add_zero, unionLenFrom_self_left]
      have hprev := hreg_a (m - 1) (by omega)
      have ha_split : a = a.take ((m - 1) * L) ++ a.drop ((m - 1) * L) := (List.take_append_drop _ a).symm
      have hdropL : (a.drop ((m - 1) * L)).length = L := by
        rw [List.length_drop, halen]
        cases m with | zero => omega | succ m' => simp [Nat.add_mul]
      let s_last : ShellIx n L := ⟨a.drop ((m - 1) * L), hdropL⟩
      have hq_a := (nablaQ_none_shell_bound hd hL hb hσ hσ1 hr hr_le hCz7 hbal hq_leaf hprev
        (s := s_last) (by simpa [s_last, ← ha_split] using hvq)
        (fun st' => hball st' none (Or.inl rfl) _ hprev (fun _ _ h => nomatch h) (fun _ _ h => nomatch h))
        hZ7).1
      simp only [s_last, ← ha_split] at hq_a
      have hnab : nablaQ (fun st' => z4f L b T0 stopped st' ov σs w a -
          z4f L b T0 stopped st' none σs w a) st q =
          -nablaQ (fun st' => z4f L b T0 stopped st' none σs w a) st q := by
        dsimp only [nablaQ, ov]; rw [z4f_eq_pa_of_eq_a, z4f_eq_pa_of_eq_a]; ring
      rw [hnab, norm_neg]
      exact hq_a.trans (mul_le_mul_of_nonneg_left
        (dpow_antitone hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) hCq0)
    | succ d ih =>
      intro j hj hvq
      have hjm : j < m := by omega
      let v := a.take (j * L)
      have hv_reg : isRegOf L b T0 stopped v = true := hreg_a j hjm
      have hv_len : v.length = j * L := by
        rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hjm.le)
      have hv_ne : v ≠ a := by
        intro h; have := congrArg List.length h; rw [hv_len, halen] at this; nlinarith
      have hv_nb : NotBelowOv ov v := by
        intro a' pa' h ⟨hav, _⟩
        dsimp only [ov] at h; cases h; have := hav.length_le; rw [hv_len, halen] at this; nlinarith
      obtain ⟨s_a, s_q, hv_sa, hv_sq, hq_ge, hincomp_a, hnotpre_q⟩ :=
        switch_step_geom hL hb hq_leaf halen hjm hv_reg hvq
      let x₁ : ShellIx n L → ℂ := fun s => z4f L b T0 stopped st₁ ov σs w (v ++ s.1)
      let y₁ : ShellIx n L → ℂ := fun s => z4f L b T0 stopped st₁ none σs w (v ++ s.1)
      let x₀ : ShellIx n L → ℂ := fun s => z4f L b T0 stopped st₀ ov σs w (v ++ s.1)
      let y₀ : ShellIx n L → ℂ := fun s => z4f L b T0 stopped st₀ none σs w (v ++ s.1)
      have hb_x1 := (hball st₁ ov (Or.inr rfl) v hv_reg hv_nb
        (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hv_ne)).2
      have hb_y1 := (hball st₁ none (Or.inl rfl) v hv_reg
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)).2
      have hb_x0 := (hball st₀ ov (Or.inr rfl) v hv_reg hv_nb
        (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hv_ne)).2
      have hb_y0 := (hball st₀ none (Or.inl rfl) v hv_reg
        (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)).2
      have hc2 := c2_mixed_diff_bound hM0 hpsi_diff hD1 hpsi_D2
        (hsub_ball hb_x1) (hsub_ball hb_x0) (hsub_ball hb_y1) (hsub_ball hb_y0)
      have hincomp_eq : ∀ s : ShellIx n L, s ≠ s_a → x₁ s = y₁ s ∧ x₀ s = y₀ s := by
        intro s hsa
        obtain ⟨h1, h2⟩ := hincomp_a s hsa
        exact ⟨z4f_eq_of_incomp_ov h1 h2, z4f_eq_of_incomp_ov h1 h2⟩
      have hrec_sub : ∀ st' : Pos n → Bool,
          z4f L b T0 stopped st' ov σs w v - z4f L b T0 stopped st' none σs w v =
          (1 - w) * ((tf (promAt T0 st') σs ov v : ℂ) - (tf (promAt T0 st') σs none v : ℂ)) +
          w * (fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => z4f L b T0 stopped st' ov σs w (v ++ s.1))) -
               fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => z4f L b T0 stopped st' none σs w (v ++ s.1)))) := by
        intro st'
        rw [z4f_eq_recur hL hv_reg (ov := ov) (st := st') (σs := σs) (w := w)
            (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hv_ne),
          z4f_eq_recur hL hv_reg (ov := none) (st := st') (σs := σs) (w := w)
            (fun _ _ h => nomatch h),
          fullV_extV_eq L (fun s => z4f L b T0 stopped st' ov σs w (v ++ s)),
          fullV_extV_eq L (fun s => z4f L b T0 stopped st' none σs w (v ++ s))]
        ring
      have hdecomp : nablaQ (fun st' => z4f L b T0 stopped st' ov σs w v -
            z4f L b T0 stopped st' none σs w v) st q =
          (1 - w) * nablaQ (fun st' => (tf (promAt T0 st') σs ov v : ℂ) -
            (tf (promAt T0 st') σs none v : ℂ)) st q +
          w * ((fullV (𝕜 := ℂ) L (extV x₁) - fullV (𝕜 := ℂ) L (extV y₁)) -
               (fullV (𝕜 := ℂ) L (extV x₀) - fullV (𝕜 := ℂ) L (extV y₀))) := by
        dsimp only [nablaQ]; rw [hrec_sub, hrec_sub]; dsimp only [x₁, y₁, x₀, y₀, st₁, st₀]; ring
      have h1w : ‖(1 : ℂ) - w‖ ≤ 3 := by
        calc ‖(1 : ℂ) - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
          _ = 1 + ‖w‖ := by simp
          _ ≤ 3 := by linarith
      have hpart0 : ‖(1 - w) * nablaQ (fun st' => (tf (promAt T0 st') σs ov v : ℂ) -
          (tf (promAt T0 st') σs none v : ℂ)) st q‖ ≤
          3 * C_0abs * dpow n ((1 - 3 * σ / 4) * (unionLenFrom v [a, q] : ℝ)) := by
        rw [norm_mul, mul_assoc]
        exact mul_le_mul h1w (hf0_mix hbal hw hq_leaf hreach hball hZ7 m hm1 halen hreg_a j hjm.le hvq)
          (norm_nonneg _) (by norm_num)
      have hw_t1 : ‖w‖ * (dpow n ((1 - σ / 8) * (L : ℝ)) *
          ∑ s : ShellIx n L, ‖(x₁ s - y₁ s) - (x₀ s - y₀ s)‖) ≤
          (C_q + (d : ℝ) * B₁) * dpow n ((1 - 3 * σ / 4) * (unionLenFrom v [a, q] : ℝ)) := by
        by_cases hsqa : s_a = s_q
        · have hsum_s : ∑ s : ShellIx n L, ‖(x₁ s - y₁ s) - (x₀ s - y₀ s)‖ =
              ‖(x₁ s_a - y₁ s_a) - (x₀ s_a - y₀ s_a)‖ := by
            rw [Finset.sum_eq_single s_a]
            · intro s _ hsne
              obtain ⟨he1, he0⟩ := hincomp_eq s hsne
              rw [he1, he0, sub_self, sub_self, sub_self, norm_zero]
            · intro h; exact absurd (Finset.mem_univ s_a) h
          rw [hsum_s]
          have hq_succ : a.take ((j + 1) * L) <+: q := by
            rw [← hv_sa, hsqa, hv_sq]; exact List.take_prefix _ _
          have hih := ih (j + 1) (by omega) hq_succ
          have hstep_u : unionLenFrom v [a, q] = L + unionLenFrom (a.take ((j + 1) * L)) [a, q] := by
            have := unionLenFrom_step (v := v) (s := s_a.1) (a := a) (q := q)
              (by rw [hv_sa]; exact List.take_prefix _ _)
              (by rw [hv_sa]; exact hq_succ)
            rw [s_a.2, hv_sa] at this; exact this
          have hcontr34 : ‖w‖ * dpow n ((1 - σ / 8) * (L : ℝ)) ≤
              dpow n ((1 - 3 * σ / 4) * (L : ℝ)) :=
            (mul_le_mul_of_nonneg_right hw (dpow_nonneg n _)).trans
              (hτ_contr.trans (dpow_antitone hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))))
          have hdp_add : dpow n ((1 - 3 * σ / 4) * (L : ℝ)) *
              dpow n ((1 - 3 * σ / 4) * (unionLenFrom (a.take ((j + 1) * L)) [a, q] : ℝ)) =
              dpow n ((1 - 3 * σ / 4) * (unionLenFrom v [a, q] : ℝ)) := by
            rw [← dpow_add, hstep_u]; congr 1; push_cast; ring
          have hnorm_eq : ‖(x₁ s_a - y₁ s_a) - (x₀ s_a - y₀ s_a)‖ =
              ‖nablaQ (fun st' => z4f L b T0 stopped st' ov σs w (a.take ((j + 1) * L)) -
                z4f L b T0 stopped st' none σs w (a.take ((j + 1) * L))) st q‖ := by
            dsimp only [x₁, y₁, x₀, y₀, nablaQ, st₁, st₀]; rw [hv_sa]
          rw [hnorm_eq, ← mul_assoc]
          calc (‖w‖ * dpow n ((1 - σ / 8) * (L : ℝ))) * _
              ≤ dpow n ((1 - 3 * σ / 4) * (L : ℝ)) *
                  ((C_q + (d : ℝ) * B₁) * dpow n ((1 - 3 * σ / 4) * (unionLenFrom (a.take ((j + 1) * L)) [a, q] : ℝ))) :=
                  mul_le_mul hcontr34 hih (norm_nonneg _) (dpow_nonneg n _)
            _ = (C_q + (d : ℝ) * B₁) * (dpow n ((1 - 3 * σ / 4) * (L : ℝ)) *
                  dpow n ((1 - 3 * σ / 4) * (unionLenFrom (a.take ((j + 1) * L)) [a, q] : ℝ))) := by ring
            _ = (C_q + (d : ℝ) * B₁) * dpow n ((1 - 3 * σ / 4) * (unionLenFrom v [a, q] : ℝ)) := by rw [hdp_add]
        · have hsum_zero : ∑ s : ShellIx n L, ‖(x₁ s - y₁ s) - (x₀ s - y₀ s)‖ = 0 := by
            refine Finset.sum_eq_zero fun s _ => ?_
            by_cases hsa : s = s_a
            · rw [hsa]
              have hnq := hnotpre_q s_a hsqa
              have heq_ov := (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) hv_reg s_a.2 hv_nb
                (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hv_ne) hov_dvd hnq).1
              have heq_none := (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := none) hv_reg s_a.2
                (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) hnq).1
              have : (x₁ s_a - y₁ s_a) - (x₀ s_a - y₀ s_a) = 0 := by
                dsimp only [x₁, y₁, x₀, y₀, st₁, st₀]; rw [heq_ov, heq_none]; ring
              rw [this, norm_zero]
            · obtain ⟨he1, he0⟩ := hincomp_eq s hsa
              rw [he1, he0, sub_self, sub_self, sub_self, norm_zero]
          rw [hsum_zero, mul_zero, mul_zero]
          exact mul_nonneg (by positivity) (dpow_nonneg n _)
      have hx0y0 : ‖x₀ - y₀‖ ≤ C_sw1 * dpow n ((1 - 3 * σ / 8) * (((m - (j + 1)) * L : ℕ) : ℝ)) := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_sw1_0 (dpow_nonneg n _))]
        intro s
        by_cases hsa : s = s_a
        · rw [hsa]
          have hsw := hsw1 hw hreach (hball st₀) m hm1 halen hreg_a (j + 1) (by omega)
          dsimp only [Pi.sub_apply, x₀, y₀]; rw [hv_sa]; exact hsw
        · have he0 := (hincomp_eq s hsa).2
          dsimp only [Pi.sub_apply]; rw [he0, sub_self, norm_zero]
          exact mul_nonneg hC_sw1_0 (dpow_nonneg n _)
      have hx1y1 : ‖x₁ - y₁‖ ≤ C_sw1 * dpow n ((1 - 3 * σ / 8) * (((m - (j + 1)) * L : ℕ) : ℝ)) := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_sw1_0 (dpow_nonneg n _))]
        intro s
        by_cases hsa : s = s_a
        · rw [hsa]
          have hsw := hsw1 hw hreach (hball st₁) m hm1 halen hreg_a (j + 1) (by omega)
          dsimp only [Pi.sub_apply, x₁, y₁]; rw [hv_sa]; exact hsw
        · have he1 := (hincomp_eq s hsa).1
          dsimp only [Pi.sub_apply]; rw [he1, sub_self, norm_zero]
          exact mul_nonneg hC_sw1_0 (dpow_nonneg n _)
      have hy1y0 : ‖y₁ - y₀‖ ≤ C_q * dpow n ((1 - σ / 2) * ((q.length - (j + 1) * L : ℕ) : ℝ)) := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCq0 (dpow_nonneg n _))]
        intro s
        by_cases hsq : s = s_q
        · rw [hsq]
          have h := (nablaQ_none_shell_bound hd hL hb hσ hσ1 hr hr_le hCz7 hbal hq_leaf hv_reg
            (s := s_q) (by rw [hv_sq]; exact List.take_prefix _ _)
            (fun st' => hball st' none (Or.inl rfl) v hv_reg (fun _ _ h => nomatch h) (fun _ _ h => nomatch h))
            hZ7).1
          have hlen_sq : (v ++ s_q.1).length = (j + 1) * L := by
            rw [List.length_append, hv_len, s_q.2]; ring
          rw [hlen_sq] at h
          exact h
        · have heq := (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := none) hv_reg s.2
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (hnotpre_q s hsq)).1
          dsimp only [Pi.sub_apply, y₁, y₀, st₁, st₀]; rw [heq, sub_self, norm_zero]
          exact mul_nonneg hCq0 (dpow_nonneg n _)
      have hw_t2 : ‖w‖ * (M * (‖x₀ - y₀‖ + ‖x₁ - y₁‖) * ‖y₁ - y₀‖) ≤
          4 * M * C_sw1 * C_q * ((n + 1 : ℕ) : ℝ) ^ (2 * L) *
            dpow n ((1 - 3 * σ / 4) * (unionLenFrom v [a, q] : ℝ)) := by
        have hlen_a : (m - (j + 1)) * L = a.length - (j + 1) * L := by rw [halen, Nat.sub_mul]
        have hdp_a : dpow n ((1 - 3 * σ / 8) * (((m - (j + 1)) * L : ℕ) : ℝ)) ≤
            dpow n ((1 - σ / 2) * ((a.length - (j + 1) * L : ℕ) : ℝ)) := by
          rw [hlen_a]
          exact dpow_antitone hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        have hsum_le : unionLenFrom v [a, q] ≤
            ((a.length - (j + 1) * L) + (q.length - (j + 1) * L)) + 2 * L := by
          have h1 := unionLenFrom_le_sum v a q
          rw [hv_len] at h1
          have ha_ge : (j + 1) * L ≤ a.length := by
            rw [halen]; exact Nat.mul_le_mul_right L (Nat.succ_le_of_lt hjm)
          have hmul : (j + 1) * L = j * L + L := by ring
          omega
        have hshift := dpow_shift_le (n := n) hd (α := 1 - σ / 2) (by linarith) (by linarith) hsum_le
        have hprod_dp : dpow n ((1 - σ / 2) * ((a.length - (j + 1) * L : ℕ) : ℝ)) *
            dpow n ((1 - σ / 2) * ((q.length - (j + 1) * L : ℕ) : ℝ)) ≤
            ((n + 1 : ℕ) : ℝ) ^ (2 * L) * dpow n ((1 - 3 * σ / 4) * (unionLenFrom v [a, q] : ℝ)) := by
          rw [← dpow_add]
          have heq : (1 - σ / 2) * ((a.length - (j + 1) * L : ℕ) : ℝ) +
              (1 - σ / 2) * ((q.length - (j + 1) * L : ℕ) : ℝ) =
              (1 - σ / 2) * (((a.length - (j + 1) * L) + (q.length - (j + 1) * L) : ℕ) : ℝ) := by
            push_cast; ring
          rw [heq]
          exact hshift.trans (mul_le_mul_of_nonneg_left
            (dpow_antitone hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
            (by positivity))
        have hsum2 : ‖x₀ - y₀‖ + ‖x₁ - y₁‖ ≤
            2 * C_sw1 * dpow n ((1 - σ / 2) * ((a.length - (j + 1) * L : ℕ) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hdp_a hC_sw1_0; linarith
        have hw2 : ‖w‖ ≤ 2 := by linarith
        calc ‖w‖ * (M * (‖x₀ - y₀‖ + ‖x₁ - y₁‖) * ‖y₁ - y₀‖)
            ≤ 2 * (M * (2 * C_sw1 * dpow n ((1 - σ / 2) * ((a.length - (j + 1) * L : ℕ) : ℝ))) *
                (C_q * dpow n ((1 - σ / 2) * ((q.length - (j + 1) * L : ℕ) : ℝ)))) := by
                refine mul_le_mul hw2 (mul_le_mul (mul_le_mul_of_nonneg_left hsum2 hM0) hy1y0
                  (norm_nonneg _) (mul_nonneg hM0 (mul_nonneg (mul_nonneg (by norm_num) hC_sw1_0) (dpow_nonneg n _))))
                  (mul_nonneg (mul_nonneg hM0 (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _))
                  (by norm_num)
          _ = (4 * M * C_sw1 * C_q) * (dpow n ((1 - σ / 2) * ((a.length - (j + 1) * L : ℕ) : ℝ)) *
                dpow n ((1 - σ / 2) * ((q.length - (j + 1) * L : ℕ) : ℝ))) := by ring
          _ ≤ (4 * M * C_sw1 * C_q) * (((n + 1 : ℕ) : ℝ) ^ (2 * L) *
                dpow n ((1 - 3 * σ / 4) * (unionLenFrom v [a, q] : ℝ))) :=
                mul_le_mul_of_nonneg_left hprod_dp (by positivity)
          _ = 4 * M * C_sw1 * C_q * ((n + 1 : ℕ) : ℝ) ^ (2 * L) *
                dpow n ((1 - 3 * σ / 4) * (unionLenFrom v [a, q] : ℝ)) := by ring
      rw [hdecomp]
      have hpart_w : ‖w * ((fullV (𝕜 := ℂ) L (extV x₁) - fullV (𝕜 := ℂ) L (extV y₁)) -
            (fullV (𝕜 := ℂ) L (extV x₀) - fullV (𝕜 := ℂ) L (extV y₀)))‖ ≤
          (C_q + (d : ℝ) * B₁ + 4 * M * C_sw1 * C_q * ((n + 1 : ℕ) : ℝ) ^ (2 * L)) *
            dpow n ((1 - 3 * σ / 4) * (unionLenFrom v [a, q] : ℝ)) := by
        rw [norm_mul]
        calc ‖w‖ * _ ≤ ‖w‖ * (dpow n ((1 - σ / 8) * (L : ℝ)) *
                ∑ s : ShellIx n L, ‖(x₁ s - y₁ s) - (x₀ s - y₀ s)‖ +
              M * (‖x₀ - y₀‖ + ‖x₁ - y₁‖) * ‖y₁ - y₀‖) :=
              mul_le_mul_of_nonneg_left hc2 (norm_nonneg w)
          _ = ‖w‖ * (dpow n ((1 - σ / 8) * (L : ℝ)) *
                ∑ s : ShellIx n L, ‖(x₁ s - y₁ s) - (x₀ s - y₀ s)‖) +
              ‖w‖ * (M * (‖x₀ - y₀‖ + ‖x₁ - y₁‖) * ‖y₁ - y₀‖) := mul_add _ _ _
          _ ≤ _ := add_le_add hw_t1 hw_t2
          _ = _ := by ring
      calc ‖_ + _‖ ≤ _ := norm_add_le _ _
        _ ≤ 3 * C_0abs * dpow n ((1 - 3 * σ / 4) * (unionLenFrom v [a, q] : ℝ)) +
              (C_q + (d : ℝ) * B₁ + 4 * M * C_sw1 * C_q * ((n + 1 : ℕ) : ℝ) ^ (2 * L)) *
                dpow n ((1 - 3 * σ / 4) * (unionLenFrom v [a, q] : ℝ)) := add_le_add hpart0 hpart_w
        _ = (C_q + ((d + 1 : ℕ) : ℝ) * B₁) *
              dpow n ((1 - 3 * σ / 4) * (unionLenFrom v [a, q] : ℝ)) := by
            dsimp [B₁]; push_cast; ring
  intro j hj hvq
  have hraw := key1 (m - j) j (by omega) hvq
  have hge : m - j ≤ unionLenFrom (a.take (j * L)) [a, q] := by
    have h1 := unionLenFrom_ge_left (a.take (j * L)) a q
    have h2 : (a.take (j * L)).length = j * L := by
      rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hj)
    rw [h2, halen] at h1
    have h3 : m - j ≤ (m - j) * L := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.sub_mul] at h3; omega
  have hlin : C_q + ((m - j : ℕ) : ℝ) * B₁ ≤
      (C_q + B₁) * (1 + (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) ^ 1 := by
    have hgeR : ((m - j : ℕ) : ℝ) ≤ (unionLenFrom (a.take (j * L)) [a, q] : ℝ) := by exact_mod_cast hge
    rw [pow_one]; nlinarith
  calc _ ≤ (C_q + ((m - j : ℕ) : ℝ) * B₁) *
            dpow n ((1 - 3 * σ / 4) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) := hraw
    _ ≤ ((C_q + B₁) * (1 + (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) ^ 1) *
          dpow n ((1 - 3 * σ / 4) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) :=
          mul_le_mul_of_nonneg_right hlin (dpow_nonneg n _)
    _ = (C_q + B₁) * ((1 + (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) ^ 1 *
          dpow n ((1 - 3 * σ / 4) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ))) := by ring
    _ ≤ (C_q + B₁) * (C_abs1 *
          dpow n ((1 - σ) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ))) :=
          mul_le_mul_of_nonneg_left (hC_abs1 _) (by positivity)
    _ = C_sw2 * dpow n ((1 - σ) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ)) := by
          dsimp [C_sw2]; ring

end SwitchProp

/-! ## 6. Product representation of `z4C`/`k3C`, last-piece bounds, and abstract telescoping -/

section ProdHelpers

variable {n : ℕ}

private lemma mx_full : ∀ h : ℕ, (full h : PTree n).mx = h
  | 0 => rfl
  | h + 1 => by
      simp only [full, PTree.mx]
      have hsup : Finset.univ.sup (fun _ : Fin (n + 1) => (full h : PTree n).mx) = h := by
        apply le_antisymm
        · exact Finset.sup_le fun _ _ => le_of_eq (mx_full h)
        · exact (mx_full h).symm.le.trans
            (Finset.le_sup (f := fun _ : Fin (n + 1) => (full h : PTree n).mx)
              (Finset.mem_univ ⟨0, Nat.succ_pos n⟩))
      rw [hsup]; omega

private lemma mx_cap_le : ∀ (h : ℕ) (t : PTree n), (cap h t).mx ≤ h
  | 0, _ => by simp [cap]
  | h + 1, .leaf => by simp [cap]
  | h + 1, .node c => by
      simp only [cap]
      have h1 := mx_node_le (k := h) (c := fun i => cap h (c i)) fun i => mx_cap_le h (c i)
      omega

private lemma mx_promAt_le : ∀ (T : PTree n) (st : Pos n → Bool), (promAt T st).mx ≤ T.mx
  | .leaf, _ => le_rfl
  | .node c, st => by
      unfold promAt
      split_ifs
      · simp [PTree.mx]
      · have hpos : 1 ≤ (node c).mx := le_trans (one_le_mn_node c) (mn_le_mx (node c))
        have h1 := mx_node_le (k := (node c).mx - 1)
          (c := fun i => promAt (c i) (fun δ => st (i :: δ))) fun i => by
            have h1' := mx_promAt_le (c i) (fun δ => st (i :: δ))
            have h2' := mx_node_ge c i
            omega
        omega

private lemma z4C_eq_zero_of_ov_prefix {L b : ℕ} (hL : 1 ≤ L)
    {T0 : PTree n} {stopped st : Pos n → Bool} {a : Pos n} {pa : ℝ}
    {σu : Bool} {σ : Pos n → Bool} {w : ℂ} {z : Pos n}
    (hreach : Reach L (isRegOf L b T0 stopped) a) (haz : a <+: z) :
    z4C L b T0 stopped st (some (a, pa)) σu σ w z = 0 := by
  obtain ⟨m, hm1, halen, hreg_a⟩ := hreach
  have key : ∀ d j f : ℕ, 1 ≤ d → j + d = m → d ≤ f →
      z4expC L b T0 stopped st (some (a, pa)) σu σ w f (a.take (j * L)) z = 0 := by
    intro d
    induction d with
    | zero => intro _ _ h1; omega
    | succ d ih =>
      intro j f _ hjd hdf
      cases f with
      | zero => omega
      | succ f' =>
        have hjm : j < m := by omega
        have hr_pre : a.take (j * L) <+: z := (List.take_prefix _ _).trans haz
        have hr_len : (a.take (j * L)).length = j * L := by
          rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hjm.le)
        have hreg : isRegOf L b T0 stopped (a.take (j * L)) = true := hreg_a j hjm
        have hlen_le : (a.take (j * L)).length + L ≤ z.length := by
          rw [hr_len]
          have h1 : (j + 1) * L ≤ a.length := by rw [halen]; exact Nat.mul_le_mul_right L (Nat.succ_le_of_lt hjm)
          have h2 := haz.length_le
          have h3 : (j + 1) * L = j * L + L := by ring
          omega
        have htake_eq : z.take ((a.take (j * L)).length + L) = a.take ((j + 1) * L) := by
          rw [hr_len, show j * L + L = (j + 1) * L by ring]
          obtain ⟨t, rfl⟩ := haz
          rw [List.take_append_of_le_length (by rw [halen]; exact Nat.mul_le_mul_right L (Nat.succ_le_of_lt hjm))]
        simp only [z4expC, hr_pre, ↓reduceIte, hreg, not_lt.mpr hlen_le, htake_eq, Option.map_some]
        cases d with
        | zero =>
            have hj1 : (j + 1) * L = a.length := by rw [halen, show j + 1 = m by omega]
            rw [hj1, List.take_length]; simp
        | succ d' =>
            split_ifs
            · rfl
            · rw [ih (j + 1) f' (by omega) (by omega) (by omega), mul_zero]
  unfold z4C
  split_ifs
  · have hm_le : m ≤ z.length + 1 := by
      have h1 := haz.length_le; rw [halen] at h1
      have h2 : m ≤ m * L := Nat.le_mul_of_pos_right m (by omega)
      omega
    simpa using key m 0 (z.length + 1) hm1 (by omega) hm_le
  · rfl

private lemma k3C_eq_zero_of_ov_prefix {L : ℕ} (hL : 1 ≤ L)
    {T : PTree n} {isReg : Pos n → Bool} {a : Pos n} {pa : ℝ}
    {σu : Bool} {σ : Pos n → Bool} {z : Pos n}
    (hreach : Reach L isReg a) (haz : a <+: z) :
    k3C L T isReg (some (a, pa)) σu σ z = 0 := by
  obtain ⟨m, hm1, halen, hreg_a⟩ := hreach
  have key : ∀ d j f : ℕ, 1 ≤ d → j + d = m → d ≤ f →
      expC L T isReg (some (a, pa)) σu σ f (a.take (j * L)) z = 0 := by
    intro d
    induction d with
    | zero => intro _ _ h1; omega
    | succ d ih =>
      intro j f _ hjd hdf
      cases f with
      | zero => omega
      | succ f' =>
        have hjm : j < m := by omega
        have hr_pre : a.take (j * L) <+: z := (List.take_prefix _ _).trans haz
        have hr_len : (a.take (j * L)).length = j * L := by
          rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hjm.le)
        have hreg : isReg (a.take (j * L)) = true := hreg_a j hjm
        have hlen_le : (a.take (j * L)).length + L ≤ z.length := by
          rw [hr_len]
          have h1 : (j + 1) * L ≤ a.length := by rw [halen]; exact Nat.mul_le_mul_right L (Nat.succ_le_of_lt hjm)
          have h2 := haz.length_le
          have h3 : (j + 1) * L = j * L + L := by ring
          omega
        have htake_eq : z.take ((a.take (j * L)).length + L) = a.take ((j + 1) * L) := by
          rw [hr_len, show j * L + L = (j + 1) * L by ring]
          obtain ⟨t, rfl⟩ := haz
          rw [List.take_append_of_le_length (by rw [halen]; exact Nat.mul_le_mul_right L (Nat.succ_le_of_lt hjm))]
        simp only [expC, hr_pre, ↓reduceIte, hreg, not_lt.mpr hlen_le, htake_eq, Option.map_some]
        cases d with
        | zero =>
            have hj1 : (j + 1) * L = a.length := by rw [halen, show j + 1 = m by omega]
            rw [hj1, List.take_length]; simp
        | succ d' =>
            split_ifs
            · rfl
            · rw [ih (j + 1) f' (by omega) (by omega) (by omega), mul_zero]
  unfold k3C
  split_ifs
  · have hm_le : m ≤ z.length + 1 := by
      have h1 := haz.length_le; rw [halen] at h1
      have h2 : m ≤ m * L := Nat.le_mul_of_pos_right m (by omega)
      omega
    simpa using key m 0 (z.length + 1) hm1 (by omega) hm_le
  · rfl

private def blkStepsAux (L : ℕ) (isReg : Pos n → Bool) (z : Pos n) : ℕ → ℕ → ℕ
  | 0, k => k
  | f + 1, k =>
      if isReg (z.take (k * L)) = true ∧ (k + 1) * L ≤ z.length then
        blkStepsAux L isReg z f (k + 1)
      else k

private def blkSteps (L : ℕ) (isReg : Pos n → Bool) (z : Pos n) : ℕ :=
  blkStepsAux L isReg z (z.length + 1) 0

private lemma blkSteps_spec {L : ℕ} (hL : 1 ≤ L) (isReg : Pos n → Bool) (z : Pos n) :
    let k := blkSteps L isReg z
    k * L ≤ z.length ∧
    (∀ j < k, isReg (z.take (j * L)) = true) ∧
    ((isReg (z.take (k * L)) = true ∧ z.length < (k + 1) * L) ∨
      isReg (z.take (k * L)) = false) := by
  have aux : ∀ (f j : ℕ), j * L ≤ z.length → z.length - j * L < f →
      (∀ i < j, isReg (z.take (i * L)) = true) →
      let k := blkStepsAux L isReg z f j
      k * L ≤ z.length ∧
      (∀ i < k, isReg (z.take (i * L)) = true) ∧
      ((isReg (z.take (k * L)) = true ∧ z.length < (k + 1) * L) ∨
        isReg (z.take (k * L)) = false) := by
    intro f
    induction f with
    | zero => intro j _ hf; omega
    | succ f ih =>
      intro j hjL hf hprev
      unfold blkStepsAux
      split_ifs with h
      · have hsub : z.length - (j + 1) * L < f := by
          have : (j + 1) * L = j * L + L := by ring
          omega
        refine ih (j + 1) h.2 hsub fun i hi => ?_
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · exact hprev i hlt
        · exact h.1
      · refine ⟨hjL, hprev, ?_⟩
        cases hreg : isReg (z.take (j * L))
        · exact Or.inr rfl
        · left; refine ⟨rfl, ?_⟩
          by_contra hge
          exact h ⟨hreg, not_lt.mp hge⟩
  exact aux (z.length + 1) 0 (by simp) (by simp) (fun _ h => by omega)

private lemma blkSteps_eq_of_isReg_eq {L : ℕ} (hL : 1 ≤ L) (isReg₁ isReg₂ : Pos n → Bool)
    (z : Pos n) (heq : ∀ j, j * L ≤ z.length → isReg₁ (z.take (j * L)) = isReg₂ (z.take (j * L))) :
    blkSteps L isReg₁ z = blkSteps L isReg₂ z := by
  have aux : ∀ (f j : ℕ), j * L ≤ z.length →
      blkStepsAux L isReg₁ z f j = blkStepsAux L isReg₂ z f j := by
    intro f
    induction f with
    | zero => intro _ _; rfl
    | succ f ih =>
      intro j hj
      simp only [blkStepsAux, heq j hj]
      split_ifs with h
      · exact ih (j + 1) h.2
      · rfl
  exact aux (z.length + 1) 0 (by simp)

private lemma z4C_eq_prod {L b : ℕ} (hL : 1 ≤ L)
    {T0 : PTree n} {stopped st : Pos n → Bool} {ov : Option (Pos n × ℝ)}
    {σu : Bool} {σ : Pos n → Bool} {w : ℂ} {z : Pos n}
    (hz : z ∈ nodes (actT b T0 stopped st))
    (hnot_pre : ∀ a pa, ov = some (a, pa) → ¬ (a <+: z)) :
    let k := blkSteps L (isRegOf L b T0 stopped) z
    z4C L b T0 stopped st ov σu σ w z =
      (∏ j ∈ range k,
        z4bA L b T0 stopped st ov σu σ w (z.take (j * L)) ((z.take ((j + 1) * L)).drop (j * L))) *
      (if isRegOf L b T0 stopped (z.take (k * L)) = true then
        z4bC L b T0 stopped st ov σu σ w (z.take (k * L)) (z.drop (k * L))
      else
        (lC (actT b T0 stopped st) σu σ (z.take (k * L)) (z.drop (k * L)) : ℂ)) := by
  intro k
  obtain ⟨hkL, hreg_lt, hterm⟩ := blkSteps_spec hL (isRegOf L b T0 stopped) z
  have hk_def : k = blkSteps L (isRegOf L b T0 stopped) z := rfl
  rw [← hk_def] at hkL hreg_lt hterm
  have key : ∀ d j f : ℕ, j + d = k → d + 1 ≤ f →
      z4expC L b T0 stopped st ov σu σ w f (z.take (j * L)) z =
        (∏ i ∈ Ico j k,
          z4bA L b T0 stopped st ov σu σ w (z.take (i * L)) ((z.take ((i + 1) * L)).drop (i * L))) *
        (if isRegOf L b T0 stopped (z.take (k * L)) = true then
          z4bC L b T0 stopped st ov σu σ w (z.take (k * L)) (z.drop (k * L))
        else
          (lC (actT b T0 stopped st) σu σ (z.take (k * L)) (z.drop (k * L)) : ℂ)) := by
    intro d
    induction d with
    | zero =>
      intro j f hj hf
      have hjk : j = k := by omega
      rw [hjk]
      cases f with
      | zero => omega
      | succ f' =>
        have hpre : z.take (k * L) <+: z := List.take_prefix _ _
        have hlen : (z.take (k * L)).length = k * L := by
          rw [List.length_take, min_eq_left hkL]
        simp only [Ico_self, prod_empty, one_mul, z4expC, hpre, ↓reduceIte, hlen]
        rcases hterm with ⟨hreg, hlt⟩ | hnr
        · have hlt' : z.length < k * L + L := by rw [show k * L + L = (k + 1) * L by ring]; exact hlt
          rw [if_pos hreg, if_pos hlt', if_pos hreg]
        · rw [if_neg (by simp [hnr]), if_neg (by simp [hnr])]
    | succ d ih =>
      intro j f hj hf
      cases f with
      | zero => omega
      | succ f' =>
        have hjk : j < k := by omega
        have hpre : z.take (j * L) <+: z := List.take_prefix _ _
        have hlen : (z.take (j * L)).length = j * L := by
          rw [List.length_take, min_eq_left (le_trans (Nat.mul_le_mul_right L hjk.le) hkL)]
        have hreg : isRegOf L b T0 stopped (z.take (j * L)) = true := hreg_lt j hjk
        have hge : (j + 1) * L ≤ z.length :=
          le_trans (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hjk)) hkL
        have hge' : j * L + L ≤ z.length := by rw [show j * L + L = (j + 1) * L by ring]; exact hge
        have hnot_ov : ov.map Prod.fst ≠ some (z.take ((j + 1) * L)) := by
          cases ov with
          | none => simp
          | some p =>
              rcases p with ⟨a, pa⟩
              simp only [Option.map_some, ne_eq, Option.some.injEq]
              intro heq
              exact hnot_pre a pa rfl (heq ▸ List.take_prefix _ _)
        simp only [z4expC, hpre, ↓reduceIte, hreg, hlen, show j * L + L = (j + 1) * L by ring,
          not_lt.mpr hge, hnot_ov]
        rw [ih (j + 1) f' (by omega) (by omega), ← mul_assoc]
        congr 1
        have hico : Ico j k = insert j (Ico (j + 1) k) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico, Finset.prod_insert (by simp)]
  unfold z4C
  rw [if_pos hz]
  have hk_le : k + 1 ≤ z.length + 1 := by
    have : k ≤ k * L := Nat.le_mul_of_pos_right k (by omega)
    omega
  have hIco : Finset.Ico 0 k = range k := by ext i; simp
  have h0 := key k 0 (z.length + 1) (by omega) hk_le
  simpa [hIco] using h0

private lemma k3C_eq_prod (hK1r : IfK1OfReal n) {L : ℕ} (hL : 1 ≤ L)
    {T : PTree n} {isReg : Pos n → Bool} {ov : Option (Pos n × ℝ)}
    {σu : Bool} {σ : Pos n → Bool} {z : Pos n}
    (hz : z ∈ nodes T) (hnot_pre : ∀ a pa, ov = some (a, pa) → ¬ (a <+: z)) :
    let k := blkSteps L isReg z
    (k3C L T isReg ov σu σ z : ℂ) =
      (∏ j ∈ range k,
        (if parS σu σ (z.take (j * L)) then (0 : ℂ)
         else blkA (𝕜 := ℂ) L (fun γ => (tf T σ ov (z.take (j * L) ++ γ) : ℂ))
           (fun γ => σ (z.take (j * L) ++ γ)) ((z.take ((j + 1) * L)).drop (j * L)))) *
      (if isReg (z.take (k * L)) = true then
        (if parS σu σ (z.take (k * L)) then (0 : ℂ)
         else blkC (𝕜 := ℂ) L (fun γ => (tf T σ ov (z.take (k * L) ++ γ) : ℂ))
           (fun γ => σ (z.take (k * L) ++ γ)) (z.drop (k * L)))
      else
        (lC T σu σ (z.take (k * L)) (z.drop (k * L)) : ℂ)) := by
  intro k
  obtain ⟨hkL, hreg_lt, hterm⟩ := blkSteps_spec hL isReg z
  have hk_def : k = blkSteps L isReg z := rfl
  rw [← hk_def] at hkL hreg_lt hterm
  have hbA_c : ∀ r s, (bA L T ov σu σ r s : ℂ) =
      if parS σu σ r then (0 : ℂ)
      else blkA (𝕜 := ℂ) L (fun γ => (tf T σ ov (r ++ γ) : ℂ)) (fun γ => σ (r ++ γ)) s := by
    intro r s; unfold bA; split_ifs
    · simp
    · exact ((hK1r L (fun γ => tf T σ ov (r ++ γ))).2.1 _ _).symm
  have hbC_c : ∀ r γ, (bC L T ov σu σ r γ : ℂ) =
      if parS σu σ r then (0 : ℂ)
      else blkC (𝕜 := ℂ) L (fun γ' => (tf T σ ov (r ++ γ') : ℂ)) (fun γ' => σ (r ++ γ')) γ := by
    intro r γ; unfold bC; split_ifs
    · simp
    · exact ((hK1r L (fun γ' => tf T σ ov (r ++ γ'))).2.2 _ _).symm
  have key : ∀ d j f : ℕ, j + d = k → d + 1 ≤ f →
      (expC L T isReg ov σu σ f (z.take (j * L)) z : ℂ) =
        (∏ i ∈ Ico j k,
          (bA L T ov σu σ (z.take (i * L)) ((z.take ((i + 1) * L)).drop (i * L)) : ℂ)) *
        (if isReg (z.take (k * L)) = true then
          (bC L T ov σu σ (z.take (k * L)) (z.drop (k * L)) : ℂ)
        else
          (lC T σu σ (z.take (k * L)) (z.drop (k * L)) : ℂ)) := by
    intro d
    induction d with
    | zero =>
      intro j f hj hf
      have hjk : j = k := by omega
      rw [hjk]
      cases f with
      | zero => omega
      | succ f' =>
        have hpre : z.take (k * L) <+: z := List.take_prefix _ _
        have hlen : (z.take (k * L)).length = k * L := by
          rw [List.length_take, min_eq_left hkL]
        simp only [Ico_self, prod_empty, one_mul, expC, hpre, ↓reduceIte, hlen]
        rcases hterm with ⟨hreg, hlt⟩ | hnr
        · have hlt' : z.length < k * L + L := by rw [show k * L + L = (k + 1) * L by ring]; exact hlt
          rw [if_pos hreg, if_pos hlt', if_pos hreg]
        · rw [if_neg (by simp [hnr]), if_neg (by simp [hnr])]
    | succ d ih =>
      intro j f hj hf
      cases f with
      | zero => omega
      | succ f' =>
        have hjk : j < k := by omega
        have hpre : z.take (j * L) <+: z := List.take_prefix _ _
        have hlen : (z.take (j * L)).length = j * L := by
          rw [List.length_take, min_eq_left (le_trans (Nat.mul_le_mul_right L hjk.le) hkL)]
        have hreg : isReg (z.take (j * L)) = true := hreg_lt j hjk
        have hge : (j + 1) * L ≤ z.length :=
          le_trans (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hjk)) hkL
        have hge' : j * L + L ≤ z.length := by rw [show j * L + L = (j + 1) * L by ring]; exact hge
        have hnot_ov : ov.map Prod.fst ≠ some (z.take ((j + 1) * L)) := by
          cases ov with
          | none => simp
          | some p =>
              rcases p with ⟨a, pa⟩
              simp only [Option.map_some, ne_eq, Option.some.injEq]
              intro heq
              exact hnot_pre a pa rfl (heq ▸ List.take_prefix _ _)
        simp only [expC, hpre, ↓reduceIte, hreg, hlen, show j * L + L = (j + 1) * L by ring,
          not_lt.mpr hge, hnot_ov, Complex.ofReal_mul]
        rw [ih (j + 1) f' (by omega) (by omega), ← mul_assoc]
        congr 1
        have hico : Ico j k = insert j (Ico (j + 1) k) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico, Finset.prod_insert (by simp)]
  unfold k3C
  rw [if_pos hz]
  have hk_le : k + 1 ≤ z.length + 1 := by
    have : k ≤ k * L := Nat.le_mul_of_pos_right k (by omega)
    omega
  have hIco : Finset.Ico 0 k = range k := by ext i; simp
  have h0 := key k 0 (z.length + 1) (by omega) hk_le
  simp only [Nat.zero_mul, List.take_zero, hIco] at h0
  rw [h0]
  congr 1
  · exact Finset.prod_congr rfl fun j _ => hbA_c _ _
  · by_cases hrk : isReg (z.take (k * L)) = true
    · rw [if_pos hrk, if_pos hrk, hbC_c]
    · rw [if_neg hrk, if_neg hrk]

private lemma isRegOf_stopped_eq_false_of_no_stop_prefix {L b : ℕ}
    {T0 : PTree n} {W θ : Pos n → ℝ} {z u : Pos n}
    (hno : ∀ y ∈ stopSet L b T0 W θ, ¬ (y <+: z)) (huz : u <+: z) :
    isRegOf L b T0 (stoppedFn L b T0 W θ) u = isRegOf L b T0 (fun _ => false) u := by
  classical
  cases hf : isRegOf L b T0 (fun _ => false) u
  · cases hs : isRegOf L b T0 (stoppedFn L b T0 W θ) u
    · rfl
    · have hu_reg := ((isRegOf_stoppedFn_iff L b T0 W θ u).1 hs).1
      rw [(isRegOf_false_iff L b T0 u).2 hu_reg] at hf; cases hf
  · have hu_reg := (isRegOf_false_iff L b T0 u).1 hf
    rw [isRegOf_stoppedFn_iff]
    by_contra hfail
    have hex : ∃ l : ℕ, l ≤ u.length ∧ u.take l ∈ regRootsT0 L b T0 ∧ θ (u.take l) ≤ W (u.take l) := by
      by_cases hWu : W u < θ u
      · by_cases hreach : isReached L b T0 W θ u
        · exact absurd ⟨hu_reg, hreach, hWu⟩ hfail
        · simp only [isReached, hu_reg, true_and, not_forall, not_lt] at hreach
          obtain ⟨v, hv_reg, hvu, _, hv_ge⟩ := hreach
          refine ⟨v.length, hvu.length_le, ?_, ?_⟩
          · rwa [prefix_take_eq hvu]
          · rwa [prefix_take_eq hvu]
      · exact ⟨u.length, le_rfl, by rwa [List.take_length], by rw [List.take_length]; exact not_lt.mp hWu⟩
    let l₀ := Nat.find hex
    have hl₀ := Nat.find_spec hex
    let y := u.take l₀
    have hy_reach : isReached L b T0 W θ y := by
      refine ⟨hl₀.2.1, fun v hv_reg hvy hne => ?_⟩
      have hvu : v <+: u := hvy.trans (List.take_prefix _ _)
      have hv_lt : v.length < l₀ := by
        have h1 := hvy.length_le
        have hyl : y.length = l₀ := by rw [List.length_take, min_eq_left hl₀.1]
        rw [hyl] at h1
        exact lt_of_le_of_ne h1 fun heq => hne (hvy.eq_of_length (by rw [hyl, heq]))
      by_contra hge
      have hv_eq : u.take v.length = v := prefix_take_eq hvu
      exact Nat.find_min hex hv_lt ⟨hvu.length_le, by rwa [hv_eq], by rw [hv_eq]; exact not_lt.mp hge⟩
    have hy_S : y ∈ stopSet L b T0 W θ := mem_stopSet_iff.2 ⟨hl₀.2.1, hy_reach, hl₀.2.2⟩
    exact hno y hy_S ((List.take_prefix l₀ u).trans huz)

private lemma last_piece_sub_le_Blast {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ} {z : Pos n} {k : ℕ}
    (hk1 : 1 ≤ k) (hkL : k * L ≤ z.length)
    (hprev : isRegOf L b T0 (stoppedFn L b T0 W θ) (z.take ((k - 1) * L)) = true)
    (hnr : isRegOf L b T0 (stoppedFn L b T0 W θ) (z.take (k * L)) = false) :
    let stopped := stoppedFn L b T0 W θ
    let rk := z.take (k * L)
    (∃ su, (shortAt b T0 stopped).sub rk = some su ∧ su.mx ≤ Blast L b) ∧
    (∀ st, ∃ sa, (actT b T0 stopped st).sub rk = some sa ∧ sa.mx ≤ Blast L b) := by
  intro stopped rk
  have hprev_le : (k - 1) * L ≤ k * L := Nat.mul_le_mul_right L (Nat.sub_le k 1)
  have hsplit : rk = z.take ((k - 1) * L) ++ rk.drop ((k - 1) * L) := by
    conv_lhs => rw [← List.take_append_drop ((k - 1) * L) rk]
    dsimp [rk]; rw [List.take_take, min_eq_left hprev_le]
  have hsL : (rk.drop ((k - 1) * L)).length = L := by
    dsimp [rk]; rw [List.length_drop, List.length_take, min_eq_left hkL]
    cases k with | zero => omega | succ k' => simp [Nat.add_mul]
  obtain ⟨hsh_all, _⟩ := shell_prefix_mn_of_isReg hL hb hprev hsL
  rw [← hsplit] at hsh_all
  have hprom_of_sub : ∀ su, (shortAt b T0 stopped).sub rk = some su → su.mx ≤ Blast L b →
      ∀ st, ∃ sa, (actT b T0 stopped st).sub rk = some sa ∧ sa.mx ≤ Blast L b := by
    intro su hsu hmx st
    have hact := sub_promAt_of_prefix_mn_ge_two rk (shortAt b T0 stopped) st su hsu fun j hj w hw => by
      obtain ⟨w', hw', hmn'⟩ := hsh_all j hj.le; rw [hw] at hw'; cases hw'; omega
    exact ⟨_, hact, (mx_promAt_le su _).trans hmx⟩
  by_cases hreg0 : rk ∈ regRootsT0 L b T0
  · have hreach_rk : isReached L b T0 W θ rk := by
      rw [hsplit]; exact isReached_shell_child hL hprev hsL (hsplit ▸ hreg0)
    have hge : θ rk ≤ W rk := by
      by_contra hlt
      have hreg_t : isRegOf L b T0 stopped rk = true :=
        (isRegOf_stoppedFn_iff L b T0 W θ rk).2 ⟨hreg0, hreach_rk, not_le.mp hlt⟩
      rw [hreg_t] at hnr; cases hnr
    have hst_rk : stopped rk = true := stoppedFn_eq_true_iff.2 (mem_stopSet_iff.2 ⟨hreg0, hreach_rk, hge⟩)
    obtain ⟨_, ⟨su0, hsu0, hmn0⟩, _, _, _⟩ :=
      mem_layoutT0_props hL T0.mx T0 le_rfl rk .regular ((mem_regRootsT0_iff L b T0 rk).1 hreg0)
    have hno_strict : ∀ j < rk.length, stopped (rk.take j) = false := by
      intro j hj
      rw [hsplit] at hj ⊢
      have hplen : (z.take ((k - 1) * L)).length = (k - 1) * L := by
        rw [List.length_take, min_eq_left (le_trans hprev_le hkL)]
      by_cases hjp : j ≤ (z.take ((k - 1) * L)).length
      · rw [List.take_append_of_le_length hjp]
        exact no_strict_stop_of_isReg hL hprev _ (List.take_prefix _ _)
      · have htake : (z.take ((k - 1) * L) ++ rk.drop ((k - 1) * L)).take j =
            z.take ((k - 1) * L) ++ (rk.drop ((k - 1) * L)).take (j - (z.take ((k - 1) * L)).length) := by
          rw [List.take_append, List.take_of_length_le (by omega)]
        rw [htake]
        exact stoppedFn_eq_false_of_lt_shell hL hprev _
          (by rw [List.length_take]; rw [List.length_append, hsL] at hj; omega)
    have hsub_sh := sub_shortAt_of_no_strict_stop b rk T0 stopped su0 hsu0 hno_strict
    obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by have := hmn0.1 rfl; omega : 1 ≤ su0.mn)
    have hsh_cap : shortAt b (node c) (fun δ => stopped (rk ++ δ)) = cap (b + 1) (node c) := by
      unfold shortAt; simp [hst_rk]
    rw [hsh_cap] at hsub_sh
    have hmx_b : (cap (b + 1) (node c)).mx ≤ Blast L b := by
      have := mx_cap_le (b + 1) (node c); unfold Blast; omega
    exact ⟨⟨cap (b + 1) (node c), hsub_sh, hmx_b⟩, hprom_of_sub (cap (b + 1) (node c)) hsub_sh hmx_b⟩
  · obtain ⟨⟨su0, hsu0, hmx0⟩, hsh_eq, _⟩ :=
      actT_sub_eq_promAt_sub_of_last (st := fun _ => false) hL hb hbal hprev hsL (hsplit ▸ hreg0)
    rw [← hsplit] at hsu0 hsh_eq
    have hsub_sh : (shortAt b T0 stopped).sub rk = some su0 := hsh_eq.trans hsu0
    exact ⟨⟨su0, hsub_sh, hmx0⟩, hprom_of_sub su0 hsub_sh hmx0⟩

private lemma mem_nodes_of_le_mn {T s : PTree n} {r δ : Pos n}
    (hsub : T.sub r = some s) (hδ : δ.length < s.mn) :
    r ++ δ ∈ nodes T := by
  rw [mem_nodes_of_sub hsub]
  obtain ⟨u, hu, hmn⟩ := sub_of_le_mn (t := s) δ hδ.le
  obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by omega : 1 ≤ u.mn)
  exact (mem_nodes_iff_sub s δ).2 ⟨c, hu⟩

private lemma mem_nodes_actT_iff_promAt_of_no_stop {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ} {st : Pos n → Bool} {z : Pos n}
    (hroot : isRegOf L b T0 (stoppedFn L b T0 W θ) [] = true)
    (hno : ∀ y ∈ stopSet L b T0 W θ, ¬ (y <+: z)) :
    let stopped := stoppedFn L b T0 W θ
    let k := blkSteps L (isRegOf L b T0 stopped) z
    (z ∈ nodes (actT b T0 stopped st) ↔ z ∈ nodes (promAt T0 st)) ∧
    (isRegOf L b T0 stopped (z.take (k * L)) = false →
      (actT b T0 stopped st).sub (z.take (k * L)) = (promAt T0 st).sub (z.take (k * L))) := by
  intro stopped k
  obtain ⟨hkL, hreg_lt, hterm⟩ := blkSteps_spec hL (isRegOf L b T0 stopped) z
  have hk_def : k = blkSteps L (isRegOf L b T0 stopped) z := rfl
  rw [← hk_def] at hkL hreg_lt hterm
  have hsplit_z : z.take (k * L) ++ z.drop (k * L) = z := List.take_append_drop _ _
  rcases hterm with ⟨hreg_k, hlt⟩ | hnr_k
  · have hreg0_k : z.take (k * L) ∈ regRootsT0 L b T0 :=
      ((isRegOf_stoppedFn_iff L b T0 W θ _).1 hreg_k).1
    obtain ⟨hsh_pre, sv', hsv', hmn'⟩ := shortAt_prefix_mn_of_isReg hL hb hreg_k
    have hact_k := sub_promAt_of_prefix_mn_ge_two (z.take (k * L)) (shortAt b T0 stopped) st sv' hsv'
      fun j hj w hw => by obtain ⟨w', hw', hmnw⟩ := hsh_pre j hj.le; rw [hw] at hw'; cases hw'; omega
    obtain ⟨_, ⟨sv, hsv, hmnv⟩, _, _, _⟩ :=
      mem_layoutT0_props hL T0.mx T0 le_rfl (z.take (k * L)) .regular ((mem_regRootsT0_iff L b T0 _).1 hreg0_k)
    have hprom_k := sub_promAt_of_prefix_mn_ge_two (z.take (k * L)) T0 st sv hsv
      fun j hj w hw => by
        obtain ⟨w', hw', hmnw⟩ := layoutT0_prefix_mn hL T0 hreg0_k hj.le
        rw [hw] at hw'; cases hw'; omega
    have hdrop_lt : (z.drop (k * L)).length < L := by
      rw [List.length_drop]; have : (k + 1) * L = k * L + L := by ring
      omega
    have hmn_act : L ≤ (promAt sv' (fun δ => st (z.take (k * L) ++ δ))).mn := by
      have := mn_le_prom (prom_promAt sv' (fun δ => st (z.take (k * L) ++ δ))); omega
    have hmn_prom : L ≤ (promAt sv (fun δ => st (z.take (k * L) ++ δ))).mn := by
      have := mn_le_prom (prom_promAt sv (fun δ => st (z.take (k * L) ++ δ)))
      have := hmnv.1 rfl; omega
    have hz1 : z ∈ nodes (actT b T0 stopped st) := by
      rw [← hsplit_z]; exact mem_nodes_of_le_mn hact_k (by omega)
    have hz2 : z ∈ nodes (promAt T0 st) := by
      rw [← hsplit_z]; exact mem_nodes_of_le_mn hprom_k (by omega)
    exact ⟨by simp [hz1, hz2], fun h => by rw [hreg_k] at h; cases h⟩
  · have hk1 : 1 ≤ k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.zero_mul, List.take_zero, hroot] at hnr_k; cases hnr_k
    have hprev := hreg_lt (k - 1) (by omega)
    have hprev_le : (k - 1) * L ≤ k * L := Nat.mul_le_mul_right L (Nat.sub_le k 1)
    have hsplit : z.take (k * L) = z.take ((k - 1) * L) ++ (z.take (k * L)).drop ((k - 1) * L) := by
      conv_lhs => rw [← List.take_append_drop ((k - 1) * L) (z.take (k * L))]
      rw [List.take_take, min_eq_left hprev_le]
    have hsL : ((z.take (k * L)).drop ((k - 1) * L)).length = L := by
      rw [List.length_drop, List.length_take, min_eq_left hkL]
      have hsub : k * L = (k - 1) * L + L := by
        obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [hk']; simp [Nat.add_mul]
      omega
    have hnot_reg0 : z.take (k * L) ∉ regRootsT0 L b T0 := by
      intro hmem
      have hfalse := (isRegOf_false_iff L b T0 (z.take (k * L))).2 hmem
      rw [← isRegOf_stopped_eq_false_of_no_stop_prefix hno (List.take_prefix _ _), hnr_k] at hfalse
      cases hfalse
    have hsub_eq := (actT_sub_eq_promAt_sub_of_last (st := st) hL hb hbal hprev hsL (hsplit ▸ hnot_reg0)).2.2
    rw [← hsplit] at hsub_eq
    refine ⟨?_, fun _ => hsub_eq⟩
    rw [← hsplit_z, mem_nodes_iff_sub, mem_nodes_iff_sub]
    cases hs : (actT b T0 stopped st).sub (z.take (k * L)) with
    | none =>
        have hs2 : (promAt T0 st).sub (z.take (k * L)) = none := hsub_eq.symm.trans hs
        have hnone : ∀ (T : PTree n) (u v : Pos n), T.sub u = none → T.sub (u ++ v) = none := by
          intro T u v
          induction u generalizing T with
          | nil => intro h; rw [sub_nil] at h; cases h
          | cons i us ih =>
              intro h; cases T with
              | leaf => simp [PTree.sub]
              | node c => simp [PTree.sub] at h ⊢; exact ih (c i) h
        rw [hnone _ _ _ hs, hnone _ _ _ hs2]
    | some s =>
        have hs2 : (promAt T0 st).sub (z.take (k * L)) = some s := hsub_eq.symm.trans hs
        rw [sub_append _ _ hs, sub_append _ _ hs2]

private lemma mem_nodes_actT_update_iff {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} {W θ : Pos n → ℝ} {st : Pos n → Bool} {z q : Pos n}
    (hroot : isRegOf L b T0 (stoppedFn L b T0 W θ) [] = true)
    (hnotq : isRegOf L b T0 (stoppedFn L b T0 W θ) (z.take (blkSteps L (isRegOf L b T0 (stoppedFn L b T0 W θ)) z * L)) = false →
      ¬ (z.take (blkSteps L (isRegOf L b T0 (stoppedFn L b T0 W θ)) z * L) <+: q)) :
    let stopped := stoppedFn L b T0 W θ
    let k := blkSteps L (isRegOf L b T0 stopped) z
    let st₁ := Function.update st q true
    let st₀ := Function.update st q false
    (z ∈ nodes (actT b T0 stopped st₁) ↔ z ∈ nodes (actT b T0 stopped st₀)) ∧
    (isRegOf L b T0 stopped (z.take (k * L)) = false →
      (actT b T0 stopped st₁).sub (z.take (k * L)) = (actT b T0 stopped st₀).sub (z.take (k * L))) := by
  intro stopped k st₁ st₀
  obtain ⟨hkL, hreg_lt, hterm⟩ := blkSteps_spec hL (isRegOf L b T0 stopped) z
  have hk_def : k = blkSteps L (isRegOf L b T0 stopped) z := rfl
  rw [← hk_def] at hkL hreg_lt hterm
  have hsplit_z : z.take (k * L) ++ z.drop (k * L) = z := List.take_append_drop _ _
  rcases hterm with ⟨hreg_k, hlt⟩ | hnr_k
  · obtain ⟨hsh_pre, sv', hsv', hmn'⟩ := shortAt_prefix_mn_of_isReg hL hb hreg_k
    have hdrop_lt : (z.drop (k * L)).length < L := by
      rw [List.length_drop]; have : (k + 1) * L = k * L + L := by ring
      omega
    have hmem : ∀ st' : Pos n → Bool, z ∈ nodes (actT b T0 stopped st') := by
      intro st'
      have hact_k := sub_promAt_of_prefix_mn_ge_two (z.take (k * L)) (shortAt b T0 stopped) st' sv' hsv'
        fun j hj w hw => by obtain ⟨w', hw', hmnw⟩ := hsh_pre j hj.le; rw [hw] at hw'; cases hw'; omega
      have hmn_act : L ≤ (promAt sv' (fun δ => st' (z.take (k * L) ++ δ))).mn := by
        have := mn_le_prom (prom_promAt sv' (fun δ => st' (z.take (k * L) ++ δ))); omega
      rw [← hsplit_z]; exact mem_nodes_of_le_mn hact_k (by omega)
    exact ⟨by simp [hmem st₁, hmem st₀], fun h => by rw [hreg_k] at h; cases h⟩
  · have hk1 : 1 ≤ k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.zero_mul, List.take_zero, hroot] at hnr_k; cases hnr_k
    have hprev := hreg_lt (k - 1) (by omega)
    have hprev_le : (k - 1) * L ≤ k * L := Nat.mul_le_mul_right L (Nat.sub_le k 1)
    have hsplit : z.take (k * L) = z.take ((k - 1) * L) ++ (z.take (k * L)).drop ((k - 1) * L) := by
      conv_lhs => rw [← List.take_append_drop ((k - 1) * L) (z.take (k * L))]
      rw [List.take_take, min_eq_left hprev_le]
    have hsL : ((z.take (k * L)).drop ((k - 1) * L)).length = L := by
      rw [List.length_drop, List.length_take, min_eq_left hkL]
      have hsub : k * L = (k - 1) * L + L := by
        obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [hk']; simp [Nat.add_mul]
      omega
    obtain ⟨hsh_all, _⟩ := shell_prefix_mn_of_isReg hL hb hprev hsL
    rw [← hsplit] at hsh_all
    obtain ⟨su, hsu, _⟩ := hsh_all (z.take (k * L)).length le_rfl
    rw [List.take_length] at hsu
    have hsub_eq : (actT b T0 stopped st₁).sub (z.take (k * L)) =
        (actT b T0 stopped st₀).sub (z.take (k * L)) :=
      sub_promAt_update_eq (hnotq hnr_k) hsu fun j hj => by
        obtain ⟨w', hw', hmn'⟩ := hsh_all j hj.le; exact ⟨w', hw', by omega⟩
    refine ⟨?_, fun _ => hsub_eq⟩
    rw [← hsplit_z, mem_nodes_iff_sub, mem_nodes_iff_sub]
    cases hs : (actT b T0 stopped st₁).sub (z.take (k * L)) with
    | none =>
        have hs2 : (actT b T0 stopped st₀).sub (z.take (k * L)) = none := hsub_eq.symm.trans hs
        have hnone : ∀ (T : PTree n) (u v : Pos n), T.sub u = none → T.sub (u ++ v) = none := by
          intro T u v
          induction u generalizing T with
          | nil => intro h; rw [sub_nil] at h; cases h
          | cons i us ih =>
              intro h; cases T with
              | leaf => simp [PTree.sub]
              | node c => simp [PTree.sub] at h ⊢; exact ih (c i) h
        rw [hnone _ _ _ hs, hnone _ _ _ hs2]
    | some s =>
        have hs2 : (actT b T0 stopped st₀).sub (z.take (k * L)) = some s := hsub_eq.symm.trans hs
        rw [sub_append _ _ hs, sub_append _ _ hs2]

/-- First-order product telescoping bound on `range m`. -/
private lemma prod_sub_prod_bound :
    ∀ (m : ℕ) (A B : ℕ → ℂ) (U : ℕ → ℝ),
      (∀ j < m, 0 ≤ U j) → (∀ j < m, ‖A j‖ ≤ U j) → (∀ j < m, ‖B j‖ ≤ U j) →
      ‖∏ j ∈ range m, A j - ∏ j ∈ range m, B j‖ ≤
        ∑ j ∈ range m, (∏ i ∈ (range m).erase j, U i) * ‖A j - B j‖
  | 0, _, _, _, _, _, _ => by simp
  | m + 1, A, B, U, hU0, hA, hB => by
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hdecomp : (∏ j ∈ range m, A j) * A m - (∏ j ∈ range m, B j) * B m =
          (∏ j ∈ range m, A j - ∏ j ∈ range m, B j) * A m +
          (∏ j ∈ range m, B j) * (A m - B m) := by ring
      rw [hdecomp]
      have hih := prod_sub_prod_bound m A B U
        (fun j hj => hU0 j (Nat.lt_succ_of_lt hj))
        (fun j hj => hA j (Nat.lt_succ_of_lt hj))
        (fun j hj => hB j (Nat.lt_succ_of_lt hj))
      have hPB : ‖∏ j ∈ range m, B j‖ ≤ ∏ j ∈ range m, U j := by
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
          (fun j hj => hB j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
      have ht1 : ‖(∏ j ∈ range m, A j - ∏ j ∈ range m, B j) * A m‖ ≤
          ∑ j ∈ range m, (∏ i ∈ (range (m + 1)).erase j, U i) * ‖A j - B j‖ := by
        rw [norm_mul]
        calc ‖∏ j ∈ range m, A j - ∏ j ∈ range m, B j‖ * ‖A m‖
            ≤ (∑ j ∈ range m, (∏ i ∈ (range m).erase j, U i) * ‖A j - B j‖) * U m :=
                mul_le_mul hih (hA m (Nat.lt_succ_self m)) (norm_nonneg _)
                  (Finset.sum_nonneg fun j hj => mul_nonneg
                    (Finset.prod_nonneg fun i hi => hU0 i (Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))))
                    (norm_nonneg _))
          _ = ∑ j ∈ range m, ((∏ i ∈ (range m).erase j, U i) * U m) * ‖A j - B j‖ := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j ∈ range m, (∏ i ∈ (range (m + 1)).erase j, U i) * ‖A j - B j‖ := by
                refine Finset.sum_congr rfl fun j hj => ?_
                congr 1
                have hjm : j < m := Finset.mem_range.mp hj
                have her : (range (m + 1)).erase j = insert m ((range m).erase j) := by
                  ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
                rw [her, Finset.prod_insert (by simp), mul_comm]
      have ht2 : ‖(∏ j ∈ range m, B j) * (A m - B m)‖ ≤
          (∏ i ∈ (range (m + 1)).erase m, U i) * ‖A m - B m‖ := by
        rw [norm_mul]
        have her : (range (m + 1)).erase m = range m := by
          ext i; simp only [Finset.mem_erase, Finset.mem_range]; omega
        rw [her]
        exact mul_le_mul_of_nonneg_right hPB (norm_nonneg _)
      rw [Finset.sum_range_succ]
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)

/-- Second-order mixed-difference product telescoping bound on `range m`. -/
private lemma prod_mixed_diff_bound :
    ∀ (m : ℕ) (A B C D : ℕ → ℂ) (U : ℕ → ℝ),
      (∀ j < m, 0 ≤ U j) →
      (∀ j < m, ‖A j‖ ≤ U j) → (∀ j < m, ‖B j‖ ≤ U j) →
      (∀ j < m, ‖C j‖ ≤ U j) → (∀ j < m, ‖D j‖ ≤ U j) →
      ‖(∏ j ∈ range m, A j - ∏ j ∈ range m, C j) - (∏ j ∈ range m, B j - ∏ j ∈ range m, D j)‖ ≤
        ∑ j ∈ range m, (∏ i ∈ (range m).erase j, U i) * ‖(A j - C j) - (B j - D j)‖ +
        ∑ j ∈ range m, ∑ l ∈ (range m).erase j,
          (∏ i ∈ ((range m).erase j).erase l, U i) *
            (‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖)
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp
  | m + 1, A, B, C, D, U, hU0, hA, hB, hC, hD => by
      have hU_m : 0 ≤ U m := hU0 m (Nat.lt_succ_self m)
      have hU_lt : ∀ j < m, 0 ≤ U j := fun j hj => hU0 j (Nat.lt_succ_of_lt hj)
      have hA_lt : ∀ j < m, ‖A j‖ ≤ U j := fun j hj => hA j (Nat.lt_succ_of_lt hj)
      have hB_lt : ∀ j < m, ‖B j‖ ≤ U j := fun j hj => hB j (Nat.lt_succ_of_lt hj)
      have hC_lt : ∀ j < m, ‖C j‖ ≤ U j := fun j hj => hC j (Nat.lt_succ_of_lt hj)
      have hD_lt : ∀ j < m, ‖D j‖ ≤ U j := fun j hj => hD j (Nat.lt_succ_of_lt hj)
      have her_m : (range (m + 1)).erase m = range m := by
        ext i; simp only [Finset.mem_erase, Finset.mem_range]; omega
      have her_lt : ∀ j < m, (range (m + 1)).erase j = insert m ((range m).erase j) := by
        intro j hjm; ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
      have her2_lt : ∀ j < m, ∀ l < m, j ≠ l →
          ((range (m + 1)).erase j).erase l = insert m (((range m).erase j).erase l) := by
        intro j hjm l hlm _; ext i
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
      have her2_ml : ∀ l < m, ((range (m + 1)).erase m).erase l = (range m).erase l := by
        intro l _; rw [her_m]
      have her2_jm : ∀ j < m, ((range (m + 1)).erase j).erase m = (range m).erase j := by
        intro j hjm; rw [her_lt j hjm, Finset.erase_insert (by simp)]
      let PA := ∏ j ∈ range m, A j
      let PB := ∏ j ∈ range m, B j
      let PC := ∏ j ∈ range m, C j
      let PD := ∏ j ∈ range m, D j
      have hdecomp :
          (∏ j ∈ range (m + 1), A j - ∏ j ∈ range (m + 1), C j) -
            (∏ j ∈ range (m + 1), B j - ∏ j ∈ range (m + 1), D j) =
          A m * ((PA - PC) - (PB - PD)) +
          ((A m - C m) - (B m - D m)) * PD +
          (A m - C m) * (PC - PD) +
          (A m - B m) * (PB - PD) := by
        simp only [Finset.prod_range_succ, PA, PB, PC, PD]; ring
      rw [hdecomp]
      have hih := prod_mixed_diff_bound m A B C D U hU_lt hA_lt hB_lt hC_lt hD_lt
      have hCD := prod_sub_prod_bound m C D U hU_lt hC_lt hD_lt
      have hBD := prod_sub_prod_bound m B D U hU_lt hB_lt hD_lt
      have hPD : ‖PD‖ ≤ ∏ i ∈ range m, U i := by
        dsimp [PD]; rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
          (fun j hj => hD_lt j (Finset.mem_range.mp hj))
      have hprod_nonneg : ∀ S : Finset ℕ, S ⊆ range (m + 1) → 0 ≤ ∏ i ∈ S, U i :=
        fun S hS => Finset.prod_nonneg fun i hi => hU0 i (Finset.mem_range.mp (hS hi))
      -- Term 1: `A m * ((PA - PC) - (PB - PD))`
      have ht1 : ‖A m * ((PA - PC) - (PB - PD))‖ ≤
          ∑ j ∈ range m, (∏ i ∈ (range (m + 1)).erase j, U i) * ‖(A j - C j) - (B j - D j)‖ +
          ∑ j ∈ range m, ∑ l ∈ (range m).erase j,
            (∏ i ∈ ((range (m + 1)).erase j).erase l, U i) *
              (‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖) := by
        rw [norm_mul]
        calc ‖A m‖ * ‖(PA - PC) - (PB - PD)‖
            ≤ U m * (∑ j ∈ range m, (∏ i ∈ (range m).erase j, U i) * ‖(A j - C j) - (B j - D j)‖ +
                ∑ j ∈ range m, ∑ l ∈ (range m).erase j,
                  (∏ i ∈ ((range m).erase j).erase l, U i) *
                    (‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖)) :=
                mul_le_mul (hA m (Nat.lt_succ_self m)) hih (norm_nonneg _) hU_m
          _ = ∑ j ∈ range m, (∏ i ∈ (range (m + 1)).erase j, U i) * ‖(A j - C j) - (B j - D j)‖ +
              ∑ j ∈ range m, ∑ l ∈ (range m).erase j,
                (∏ i ∈ ((range (m + 1)).erase j).erase l, U i) *
                  (‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖) := by
                rw [mul_add, Finset.mul_sum, Finset.mul_sum]
                congr 1
                · refine Finset.sum_congr rfl fun j hj => ?_
                  rw [her_lt j (Finset.mem_range.mp hj), Finset.prod_insert (by simp)]; ring
                · refine Finset.sum_congr rfl fun j hj => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun l hl => ?_
                  have hjm := Finset.mem_range.mp hj
                  have hlm := Finset.mem_range.mp (Finset.mem_of_mem_erase hl)
                  have hne := (Finset.ne_of_mem_erase hl).symm
                  rw [her2_lt j hjm l hlm hne, Finset.prod_insert (by simp)]; ring
      -- Term 2: `((A m - C m) - (B m - D m)) * PD`
      have ht2 : ‖((A m - C m) - (B m - D m)) * PD‖ ≤
          (∏ i ∈ (range (m + 1)).erase m, U i) * ‖(A m - C m) - (B m - D m)‖ := by
        rw [norm_mul, her_m, mul_comm]
        exact mul_le_mul_of_nonneg_right hPD (norm_nonneg _)
      -- Term 3: `(A m - C m) * (PC - PD)` → `j = m, l < m`
      have ht3 : ‖(A m - C m) * (PC - PD)‖ ≤
          ∑ l ∈ (range (m + 1)).erase m,
            (∏ i ∈ ((range (m + 1)).erase m).erase l, U i) *
              (‖A m - C m‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B m - D m‖) := by
        rw [norm_mul]
        calc ‖A m - C m‖ * ‖PC - PD‖
            ≤ ‖A m - C m‖ * ∑ l ∈ range m, (∏ i ∈ (range m).erase l, U i) * ‖C l - D l‖ :=
                mul_le_mul_of_nonneg_left hCD (norm_nonneg _)
          _ = ∑ l ∈ range m, (∏ i ∈ (range m).erase l, U i) * (‖A m - C m‖ * ‖C l - D l‖) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
          _ ≤ ∑ l ∈ range m, (∏ i ∈ ((range (m + 1)).erase m).erase l, U i) *
                (‖A m - C m‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B m - D m‖) := by
                refine Finset.sum_le_sum fun l hl => ?_
                rw [her2_ml l (Finset.mem_range.mp hl)]
                refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))) ?_
                exact Finset.prod_nonneg fun i hi => hU_lt i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))
          _ = ∑ l ∈ (range (m + 1)).erase m,
                (∏ i ∈ ((range (m + 1)).erase m).erase l, U i) *
                  (‖A m - C m‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B m - D m‖) := by rw [her_m]
      -- Term 4: `(A m - B m) * (PB - PD)` → `j < m, l = m`
      have ht4 : ‖(A m - B m) * (PB - PD)‖ ≤
          ∑ j ∈ range m,
            (∏ i ∈ ((range (m + 1)).erase j).erase m, U i) *
              (‖A j - C j‖ * ‖C m - D m‖ + ‖A m - B m‖ * ‖B j - D j‖) := by
        rw [norm_mul]
        calc ‖A m - B m‖ * ‖PB - PD‖
            ≤ ‖A m - B m‖ * ∑ j ∈ range m, (∏ i ∈ (range m).erase j, U i) * ‖B j - D j‖ :=
                mul_le_mul_of_nonneg_left hBD (norm_nonneg _)
          _ = ∑ j ∈ range m, (∏ i ∈ (range m).erase j, U i) * (‖A m - B m‖ * ‖B j - D j‖) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ j ∈ range m, (∏ i ∈ ((range (m + 1)).erase j).erase m, U i) *
                (‖A j - C j‖ * ‖C m - D m‖ + ‖A m - B m‖ * ‖B j - D j‖) := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [her2_jm j (Finset.mem_range.mp hj)]
                refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))) ?_
                exact Finset.prod_nonneg fun i hi => hU_lt i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))
      -- Reassemble the `range (m + 1)` single and double sums
      have hrhs_split :
          ∑ j ∈ range (m + 1), (∏ i ∈ (range (m + 1)).erase j, U i) * ‖(A j - C j) - (B j - D j)‖ +
          ∑ j ∈ range (m + 1), ∑ l ∈ (range (m + 1)).erase j,
            (∏ i ∈ ((range (m + 1)).erase j).erase l, U i) *
              (‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖) =
          (∑ j ∈ range m, (∏ i ∈ (range (m + 1)).erase j, U i) * ‖(A j - C j) - (B j - D j)‖ +
           ∑ j ∈ range m, ∑ l ∈ (range m).erase j,
             (∏ i ∈ ((range (m + 1)).erase j).erase l, U i) *
               (‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖)) +
          (∏ i ∈ (range (m + 1)).erase m, U i) * ‖(A m - C m) - (B m - D m)‖ +
          ∑ l ∈ (range (m + 1)).erase m,
            (∏ i ∈ ((range (m + 1)).erase m).erase l, U i) *
              (‖A m - C m‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B m - D m‖) +
          ∑ j ∈ range m,
            (∏ i ∈ ((range (m + 1)).erase j).erase m, U i) *
              (‖A j - C j‖ * ‖C m - D m‖ + ‖A m - B m‖ * ‖B j - D j‖) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hinner : ∑ j ∈ range m, ∑ l ∈ (range (m + 1)).erase j,
            (∏ i ∈ ((range (m + 1)).erase j).erase l, U i) *
              (‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖) =
            ∑ j ∈ range m, ∑ l ∈ (range m).erase j,
              (∏ i ∈ ((range (m + 1)).erase j).erase l, U i) *
                (‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖) +
            ∑ j ∈ range m,
              (∏ i ∈ ((range (m + 1)).erase j).erase m, U i) *
                (‖A j - C j‖ * ‖C m - D m‖ + ‖A m - B m‖ * ‖B j - D j‖) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [her_lt j (Finset.mem_range.mp hj), Finset.sum_insert (by simp), add_comm]
        rw [hinner]; ring
      rw [hrhs_split]
      have htri1 := norm_add_le
        (A m * ((PA - PC) - (PB - PD)) + ((A m - C m) - (B m - D m)) * PD + (A m - C m) * (PC - PD))
        ((A m - B m) * (PB - PD))
      have htri2 := norm_add_le
        (A m * ((PA - PC) - (PB - PD)) + ((A m - C m) - (B m - D m)) * PD)
        ((A m - C m) * (PC - PD))
      have htri3 := norm_add_le
        (A m * ((PA - PC) - (PB - PD)))
        (((A m - C m) - (B m - D m)) * PD)
      linarith

/-- Bound `‖fderiv ℂ F u v‖ ≤ M * ∑ s, ‖v s‖` from `‖iteratedFDeriv ℂ 1 F u‖ ≤ M`. -/
private lemma blk_fderiv_le_sum {L : ℕ} {F : (ShellIx n L → ℂ) → ℂ} {c : ShellIx n L → ℂ}
    {R M : ℝ} (hM0 : 0 ≤ M) (hD1 : ∀ u ∈ ball c R, ‖iteratedFDeriv ℂ 1 F u‖ ≤ M)
    {u : ShellIx n L → ℂ} (hu : u ∈ ball c R) (v : ShellIx n L → ℂ) :
    ‖fderiv ℂ F u v‖ ≤ M * ∑ s : ShellIx n L, ‖v s‖ := by
  have hv_le : ‖v‖ ≤ ∑ s : ShellIx n L, ‖v s‖ := by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun s _ => norm_nonneg _)]
    intro s
    exact Finset.single_le_sum (fun s' _ => norm_nonneg (v s')) (Finset.mem_univ s)
  calc ‖fderiv ℂ F u v‖ ≤ ‖fderiv ℂ F u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℂ 1 F u‖ * ‖v‖ := by rw [norm_iteratedFDeriv_one]
    _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (hD1 u hu) (norm_nonneg v)
    _ ≤ M * ∑ s : ShellIx n L, ‖v s‖ := mul_le_mul_of_nonneg_left hv_le hM0

/-- Uniform `C²` mixed-difference bound for `blkA`/`blkC` from `IfK1Holo` bounds. -/
private lemma blk_mixed_diff_bound {L : ℕ} {F : (ShellIx n L → ℂ) → ℂ} {c : ShellIx n L → ℂ}
    {R M : ℝ} (hM0 : 0 ≤ M) (hF : DifferentiableOn ℂ F (ball c R))
    (hD1 : ∀ u ∈ ball c R, ‖iteratedFDeriv ℂ 1 F u‖ ≤ M)
    (hD2 : ∀ u ∈ ball c R, ‖iteratedFDeriv ℂ 2 F u‖ ≤ M)
    {x₁ x₀ y₁ y₀ : ShellIx n L → ℂ}
    (hx₁ : x₁ ∈ ball c R) (hx₀ : x₀ ∈ ball c R) (hy₁ : y₁ ∈ ball c R) (hy₀ : y₀ ∈ ball c R) :
    ‖(F x₁ - F y₁) - (F x₀ - F y₀)‖ ≤
      M * ∑ s : ShellIx n L, ‖(x₁ s - y₁ s) - (x₀ s - y₀ s)‖ +
        M * (‖x₀ - y₀‖ + ‖x₁ - y₁‖) * ‖y₁ - y₀‖ :=
  c2_mixed_diff_bound hM0 hF (fun u hu v => blk_fderiv_le_sum hM0 hD1 hu v) hD2 hx₁ hx₀ hy₁ hy₀

end ProdHelpers

/-! ## 7. Case `(c)` bounds (1)–(6) (`¬ (a <+: z)`) -/

section CaseCBounds

variable {n : ℕ}

private lemma sum_shell_stopSet_le {L : ℕ} (S : Finset (Pos n)) (r : Pos n) (f : Pos n → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    ∑ s : ShellIx n L, ∑ y ∈ S.filter (fun y => r ++ s.1 <+: y), f y ≤
      ∑ y ∈ S.filter (fun y => r <+: y ∧ r.length + L ≤ y.length), f y := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ShellIx n L)) : Set (ShellIx n L))
      (fun s => S.filter (fun y => r ++ s.1 <+: y)) := by
    intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have hp1 : r ++ s₁.1 <+: y := (Finset.mem_filter.mp hy₁).2
    have hp2 : r ++ s₂.1 <+: y := (Finset.mem_filter.mp hy₂).2
    have heq1 : y.take (r.length + L) = r ++ s₁.1 := by
      have := prefix_take_eq hp1; rwa [List.length_append, s₁.2] at this
    have heq2 : y.take (r.length + L) = r ++ s₂.1 := by
      have := prefix_take_eq hp2; rwa [List.length_append, s₂.2] at this
    apply hne; apply Subtype.ext
    exact List.append_cancel_left (heq1.symm.trans heq2)
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hf y)
  intro y hy
  obtain ⟨s, _, hys⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hyS, hpre⟩ := Finset.mem_filter.mp hys
  refine Finset.mem_filter.mpr ⟨hyS, (List.prefix_append r s.1).trans hpre, ?_⟩
  have hlen := hpre.length_le; rwa [List.length_append, s.2] at hlen

private lemma U_prod_bounds (hd : 2 ≤ n + 1) {L k : ℕ} {σ U_tail : ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) (hUt1 : 1 ≤ U_tail) :
    let U : ℕ → ℝ := fun j => if j < k then dpow n ((1 - σ) * (L : ℝ)) else U_tail
    (∀ j < k + 1, 0 ≤ U j) ∧
    (∏ j ∈ range (k + 1), U j = U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ))) ∧
    (∀ j ∈ range (k + 1),
      ∏ i ∈ (range (k + 1)).erase j, U i ≤
        ((n + 1 : ℕ) : ℝ) ^ L * U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ))) ∧
    (∀ j ∈ range (k + 1), ∀ l ∈ (range (k + 1)).erase j,
      ∏ i ∈ ((range (k + 1)).erase j).erase l, U i ≤
        ((n + 1 : ℕ) : ℝ) ^ (2 * L) * U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ))) := by
  intro U
  have hdp0 : 0 ≤ dpow n ((1 - σ) * (L : ℝ)) := dpow_nonneg n _
  have hU0 : ∀ j < k + 1, 0 ≤ U j := fun j _ => by dsimp [U]; split_ifs <;> linarith
  have hdp_le_U : ∀ j, dpow n ((1 - σ) * (L : ℝ)) ≤ U j := fun j => by
    dsimp [U]; split_ifs
    · exact le_rfl
    · exact (dpow_le_one hd (by positivity)).trans hUt1
  have h1_le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ L * dpow n ((1 - σ) * (L : ℝ)) := by
    simpa [dpow_zero] using dpow_shift_le (n := n) hd (α := 1 - σ) (by linarith) (by linarith)
      (a := L) (b := 0) (C := L) (by omega)
  have hprod : ∏ j ∈ range (k + 1), U j = U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) := by
    rw [Finset.prod_range_succ]
    have hlt : ∏ j ∈ range k, U j = (dpow n ((1 - σ) * (L : ℝ))) ^ k := by
      rw [Finset.prod_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj),
        Finset.prod_const, Finset.card_range]
    rw [hlt, show U k = U_tail by simp [U], mul_comm, ← dpow_nat_mul]
    congr 2; push_cast; ring
  have her1 : ∀ j ∈ range (k + 1),
      ∏ i ∈ (range (k + 1)).erase j, U i ≤
        ((n + 1 : ℕ) : ℝ) ^ L * U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) := by
    intro j hj
    have hpe0 : 0 ≤ ∏ i ∈ (range (k + 1)).erase j, U i :=
      Finset.prod_nonneg fun i hi => hU0 i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))
    calc ∏ i ∈ (range (k + 1)).erase j, U i
        = 1 * ∏ i ∈ (range (k + 1)).erase j, U i := (one_mul _).symm
      _ ≤ (((n + 1 : ℕ) : ℝ) ^ L * dpow n ((1 - σ) * (L : ℝ))) *
            ∏ i ∈ (range (k + 1)).erase j, U i := mul_le_mul_of_nonneg_right h1_le hpe0
      _ = ((n + 1 : ℕ) : ℝ) ^ L *
            (dpow n ((1 - σ) * (L : ℝ)) * ∏ i ∈ (range (k + 1)).erase j, U i) := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ L * (U j * ∏ i ∈ (range (k + 1)).erase j, U i) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdp_le_U j) hpe0) (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) ^ L * ∏ i ∈ range (k + 1), U i := by
            rw [Finset.mul_prod_erase _ U hj]
      _ = ((n + 1 : ℕ) : ℝ) ^ L * U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) := by
            rw [hprod]; ring
  have her2 : ∀ j ∈ range (k + 1), ∀ l ∈ (range (k + 1)).erase j,
      ∏ i ∈ ((range (k + 1)).erase j).erase l, U i ≤
        ((n + 1 : ℕ) : ℝ) ^ (2 * L) * U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) := by
    intro j hj l hl
    have hpe0 : 0 ≤ ∏ i ∈ ((range (k + 1)).erase j).erase l, U i :=
      Finset.prod_nonneg fun i hi =>
        hU0 i (Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))
    have h1_sq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (2 * L) * (dpow n ((1 - σ) * (L : ℝ)) * dpow n ((1 - σ) * (L : ℝ))) := by
      have hsq := mul_le_mul h1_le h1_le zero_le_one (by positivity)
      have hpow : ((n + 1 : ℕ) : ℝ) ^ L * ((n + 1 : ℕ) : ℝ) ^ L = ((n + 1 : ℕ) : ℝ) ^ (2 * L) := by
        rw [← pow_add, two_mul]
      linarith [show (((n + 1 : ℕ) : ℝ) ^ L * dpow n ((1 - σ) * (L : ℝ))) *
          (((n + 1 : ℕ) : ℝ) ^ L * dpow n ((1 - σ) * (L : ℝ))) =
          ((n + 1 : ℕ) : ℝ) ^ (2 * L) * (dpow n ((1 - σ) * (L : ℝ)) * dpow n ((1 - σ) * (L : ℝ))) by
            rw [← hpow]; ring]
    calc ∏ i ∈ ((range (k + 1)).erase j).erase l, U i
        = 1 * ∏ i ∈ ((range (k + 1)).erase j).erase l, U i := (one_mul _).symm
      _ ≤ (((n + 1 : ℕ) : ℝ) ^ (2 * L) * (dpow n ((1 - σ) * (L : ℝ)) * dpow n ((1 - σ) * (L : ℝ)))) *
            ∏ i ∈ ((range (k + 1)).erase j).erase l, U i := mul_le_mul_of_nonneg_right h1_sq hpe0
      _ = ((n + 1 : ℕ) : ℝ) ^ (2 * L) *
            ((dpow n ((1 - σ) * (L : ℝ)) * dpow n ((1 - σ) * (L : ℝ))) *
              ∏ i ∈ ((range (k + 1)).erase j).erase l, U i) := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ (2 * L) *
            ((U j * U l) * ∏ i ∈ ((range (k + 1)).erase j).erase l, U i) := by
            have hmul := mul_le_mul (hdp_le_U j) (hdp_le_U l) hdp0 (hU0 j (Finset.mem_range.mp hj))
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmul hpe0) (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) ^ (2 * L) *
            (U j * (U l * ∏ i ∈ ((range (k + 1)).erase j).erase l, U i)) := by ring
      _ = ((n + 1 : ℕ) : ℝ) ^ (2 * L) * ∏ i ∈ range (k + 1), U i := by
            rw [Finset.mul_prod_erase _ U hl, Finset.mul_prod_erase _ U hj]
      _ = ((n + 1 : ℕ) : ℝ) ^ (2 * L) * U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) := by
            rw [hprod]; ring
  exact ⟨hU0, hprod, her1, her2⟩

private def blkFac (L : ℕ) (σu : Bool) (σ : Pos n → Bool) (z : Pos n) (k j : ℕ)
    (x : ShellIx n L → ℂ) : ℂ :=
  if j < k then
    if parS σu σ (z.take (j * L)) then 0
    else blkA (𝕜 := ℂ) L (extV x) (fun γ => σ (z.take (j * L) ++ γ))
      ((z.take ((j + 1) * L)).drop (j * L))
  else
    if parS σu σ (z.take (k * L)) then 0
    else blkC (𝕜 := ℂ) L (extV x) (fun γ => σ (z.take (k * L) ++ γ)) (z.drop (k * L))

private def z4Fac (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (z : Pos n) (k j : ℕ) : ℂ :=
  if j < k then
    z4bA L b T0 stopped st ov σu σ w (z.take (j * L)) ((z.take ((j + 1) * L)).drop (j * L))
  else if isRegOf L b T0 stopped (z.take (k * L)) = true then
    z4bC L b T0 stopped st ov σu σ w (z.take (k * L)) (z.drop (k * L))
  else
    (lC (actT b T0 stopped st) σu σ (z.take (k * L)) (z.drop (k * L)) : ℂ)

private def f0Fac (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σu : Bool) (σ : Pos n → Bool) (z : Pos n) (k j : ℕ) : ℂ :=
  if j < k then
    if parS σu σ (z.take (j * L)) then (0 : ℂ)
    else blkA (𝕜 := ℂ) L (fun γ => (tf (promAt T0 st) σ ov (z.take (j * L) ++ γ) : ℂ))
      (fun γ => σ (z.take (j * L) ++ γ)) ((z.take ((j + 1) * L)).drop (j * L))
  else if isRegOf L b T0 stopped (z.take (k * L)) = true then
    if parS σu σ (z.take (k * L)) then (0 : ℂ)
    else blkC (𝕜 := ℂ) L (fun γ => (tf (promAt T0 st) σ ov (z.take (k * L) ++ γ) : ℂ))
      (fun γ => σ (z.take (k * L) ++ γ)) (z.drop (k * L))
  else
    (lC (promAt T0 st) σu σ (z.take (k * L)) (z.drop (k * L)) : ℂ)

private lemma z4C_eq_prod_fac {L b : ℕ} (hL : 1 ≤ L)
    {T0 : PTree n} {stopped st : Pos n → Bool} {ov : Option (Pos n × ℝ)}
    {σu : Bool} {σ : Pos n → Bool} {w : ℂ} {z : Pos n}
    (hz : z ∈ nodes (actT b T0 stopped st))
    (hnot_pre : ∀ a pa, ov = some (a, pa) → ¬ (a <+: z)) :
    let k := blkSteps L (isRegOf L b T0 stopped) z
    z4C L b T0 stopped st ov σu σ w z =
      ∏ j ∈ range (k + 1), z4Fac L b T0 stopped st ov σu σ w z k j := by
  intro k
  rw [z4C_eq_prod hL hz hnot_pre, Finset.prod_range_succ]
  congr 1
  · exact Finset.prod_congr rfl fun j hj => by simp [z4Fac, Finset.mem_range.mp hj]
  · dsimp only [z4Fac]; rw [if_neg (lt_irrefl k)]

private lemma k3C_eq_prod_fac (hK1r : IfK1OfReal n) {L b : ℕ} (hL : 1 ≤ L)
    {T0 : PTree n} {W θ : Pos n → ℝ} {st : Pos n → Bool} {ov : Option (Pos n × ℝ)}
    {σu : Bool} {σ : Pos n → Bool} {z : Pos n}
    (hz : z ∈ nodes (promAt T0 st))
    (hno : ∀ y ∈ stopSet L b T0 W θ, ¬ (y <+: z))
    (hnot_pre : ∀ a pa, ov = some (a, pa) → ¬ (a <+: z)) :
    let stopped := stoppedFn L b T0 W θ
    let k := blkSteps L (isRegOf L b T0 stopped) z
    (k3C L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) ov σu σ z : ℂ) =
      ∏ j ∈ range (k + 1), f0Fac L b T0 stopped st ov σu σ z k j := by
  intro stopped k
  have hisReg : ∀ j, j * L ≤ z.length →
      isRegOf L b T0 stopped (z.take (j * L)) = isRegOf L b T0 (fun _ => false) (z.take (j * L)) :=
    fun j _ => isRegOf_stopped_eq_false_of_no_stop_prefix hno (List.take_prefix _ _)
  have hk_eq : blkSteps L (isRegOf L b T0 (fun _ => false)) z = k :=
    (blkSteps_eq_of_isReg_eq hL _ _ z hisReg).symm
  have hkL : k * L ≤ z.length := (blkSteps_spec hL (isRegOf L b T0 stopped) z).1
  rw [k3C_eq_prod hK1r hL hz hnot_pre, hk_eq, ← hisReg k hkL, Finset.prod_range_succ]
  congr 1
  · exact Finset.prod_congr rfl fun j hj => by simp [f0Fac, Finset.mem_range.mp hj]
  · simp [f0Fac]

private lemma blkFac_props {L k j : ℕ} {σ r_eff M U_tail : ℝ}
    (hM0 : 0 ≤ M) (hMU : M ≤ U_tail) (hr : 0 < r_eff)
    {σu : Bool} {σs : Pos n → Bool} {z : Pos n}
    (hblkA : ∀ (τ : Pos n → Bool) (s : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) (ball (neut n L) r_eff) ∧
      (∀ x ∈ ball (neut n L) r_eff, ‖blkA (𝕜 := ℂ) L (extV x) τ s‖ ≤ dpow n ((1 - σ) * (L : ℝ))) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) x‖ ≤ M)
    (hblkC : ∀ (τ : Pos n → Bool) (γ : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) (ball (neut n L) r_eff) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) x‖ ≤ M) :
    let F := blkFac L σu σs z k j
    let U : ℕ → ℝ := fun i => if i < k then dpow n ((1 - σ) * (L : ℝ)) else U_tail
    DifferentiableOn ℂ F (ball (neut n L) r_eff) ∧
    (∀ x ∈ ball (neut n L) r_eff, ‖F x‖ ≤ U j) ∧
    (∀ x ∈ ball (neut n L) r_eff, ‖iteratedFDeriv ℂ 1 F x‖ ≤ M) ∧
    (∀ x ∈ ball (neut n L) r_eff, ‖iteratedFDeriv ℂ 2 F x‖ ≤ M) := by
  intro F U
  have hconst0 : DifferentiableOn ℂ (fun _ : ShellIx n L → ℂ => (0 : ℂ)) (ball (neut n L) r_eff) ∧
      (∀ d : ℕ, ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun _ : ShellIx n L → ℂ => (0 : ℂ)) x‖ ≤ M) := by
    refine ⟨differentiableOn_const _, fun d x _ => ?_⟩
    cases d with
    | zero => simp [hM0]
    | succ d' => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero d'), hM0]
  by_cases hjk : j < k
  · have hU_eq : U j = dpow n ((1 - σ) * (L : ℝ)) := if_pos hjk
    by_cases hpar : parS σu σs (z.take (j * L)) = true
    · have hF_eq : F = fun _ => 0 := by funext x; simp [F, blkFac, hjk, hpar]
      rw [hF_eq, hU_eq]
      exact ⟨hconst0.1, fun x _ => by simp [dpow_nonneg],
        fun x hx => hconst0.2 1 x hx, fun x hx => hconst0.2 2 x hx⟩
    · have hF_eq : F = fun x => blkA (𝕜 := ℂ) L (extV x) (fun γ => σs (z.take (j * L) ++ γ))
          ((z.take ((j + 1) * L)).drop (j * L)) := by funext x; simp [F, blkFac, hjk, hpar]
      obtain ⟨hdiff, hnorm, hderiv⟩ := hblkA (fun γ => σs (z.take (j * L) ++ γ)) ((z.take ((j + 1) * L)).drop (j * L))
      rw [hF_eq, hU_eq]
      exact ⟨hdiff, hnorm, fun x hx => hderiv 1 (by omega) x hx, fun x hx => hderiv 2 (by omega) x hx⟩
  · have hU_eq : U j = U_tail := if_neg hjk
    by_cases hpar : parS σu σs (z.take (k * L)) = true
    · have hF_eq : F = fun _ => 0 := by funext x; simp [F, blkFac, hjk, hpar]
      rw [hF_eq, hU_eq]
      exact ⟨hconst0.1, fun x _ => by simp; linarith,
        fun x hx => hconst0.2 1 x hx, fun x hx => hconst0.2 2 x hx⟩
    · have hF_eq : F = fun x => blkC (𝕜 := ℂ) L (extV x) (fun γ => σs (z.take (k * L) ++ γ))
          (z.drop (k * L)) := by funext x; simp [F, blkFac, hjk, hpar]
      obtain ⟨hdiff, hderiv⟩ := hblkC (fun γ => σs (z.take (k * L) ++ γ)) (z.drop (k * L))
      rw [hF_eq, hU_eq]
      refine ⟨hdiff, fun x hx => ?_, fun x hx => hderiv 1 (by omega) x hx, fun x hx => hderiv 2 (by omega) x hx⟩
      have h0 := hderiv 0 (by omega) x hx
      rw [norm_iteratedFDeriv_zero] at h0
      exact h0.trans hMU

private lemma z4Fac_eq_blkFac {L b : ℕ} {T0 : PTree n} {stopped st : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {σu : Bool} {σs : Pos n → Bool} {w : ℂ} {z : Pos n} {k j : ℕ}
    (hj : j ≤ k) (hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true) :
    z4Fac L b T0 stopped st ov σu σs w z k j =
      blkFac L σu σs z k j (fun s : ShellIx n L =>
        z4f L b T0 stopped st ov σs w (z.take (j * L) ++ s.1)) := by
  by_cases hjk : j < k
  · simp only [z4Fac, blkFac, hjk, ↓reduceIte, z4bA]
    split_ifs
    · rfl
    · exact (blkA_extV_eq L (fun γ => z4f L b T0 stopped st ov σs w (z.take (j * L) ++ γ)) _ _).symm
  · have hjk_eq : j = k := by omega
    subst hjk_eq
    have hrk : isRegOf L b T0 stopped (z.take (j * L)) = true := hreg.resolve_left hjk
    simp only [z4Fac, blkFac, hjk, ↓reduceIte, hrk, z4bC]
    split_ifs
    · rfl
    · exact (blkC_extV_eq L (fun γ => z4f L b T0 stopped st ov σs w (z.take (j * L) ++ γ)) _ _).symm

private lemma f0Fac_eq_blkFac {L b : ℕ} {T0 : PTree n} {stopped st : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {σu : Bool} {σs : Pos n → Bool} {z : Pos n} {k j : ℕ}
    (hj : j ≤ k) (hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true) :
    f0Fac L b T0 stopped st ov σu σs z k j =
      blkFac L σu σs z k j (fun s : ShellIx n L =>
        (tf (promAt T0 st) σs ov (z.take (j * L) ++ s.1) : ℂ)) := by
  by_cases hjk : j < k
  · simp only [f0Fac, blkFac, hjk, ↓reduceIte]
    split_ifs
    · rfl
    · exact (blkA_extV_eq L (fun γ => (tf (promAt T0 st) σs ov (z.take (j * L) ++ γ) : ℂ)) _ _).symm
  · have hjk_eq : j = k := by omega
    subst hjk_eq
    have hrk : isRegOf L b T0 stopped (z.take (j * L)) = true := hreg.resolve_left hjk
    simp only [f0Fac, blkFac, hjk, ↓reduceIte, hrk]
    split_ifs
    · rfl
    · exact (blkC_extV_eq L (fun γ => (tf (promAt T0 st) σs ov (z.take (j * L) ++ γ) : ℂ)) _ _).symm

/-- Depth bound `z.length ≤ k * L + Blast L b` and `|lC| ≤ M_last` for any `z ∈ nodes (actT ...)`. -/
private lemma z_length_and_lC_le {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {M_last : ℝ} (hMl0 : 0 ≤ M_last)
    (hlC_bdd : ∀ s : PTree n, s.mx ≤ Blast L b → ∀ (σ : Pos n → Bool) (γ : Pos n),
      γ ∈ nodes s → |lastC s σ γ| ≤ M_last)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ} {st : Pos n → Bool}
    {σu : Bool} {σs : Pos n → Bool} {z : Pos n}
    (hroot : isRegOf L b T0 (stoppedFn L b T0 W θ) [] = true)
    (hz : z ∈ nodes (actT b T0 (stoppedFn L b T0 W θ) st)) :
    let stopped := stoppedFn L b T0 W θ
    let k := blkSteps L (isRegOf L b T0 stopped) z
    z.length ≤ k * L + Blast L b ∧
    (isRegOf L b T0 stopped (z.take (k * L)) = false →
      ‖(lC (actT b T0 stopped st) σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ)‖ ≤ M_last) := by
  intro stopped k
  obtain ⟨hkL, hreg_lt, hterm⟩ := blkSteps_spec hL (isRegOf L b T0 stopped) z
  have hk_def : k = blkSteps L (isRegOf L b T0 stopped) z := rfl
  rw [← hk_def] at hkL hreg_lt hterm
  rcases hterm with ⟨hreg_k, hlt⟩ | hnr_k
  · refine ⟨?_, fun h => by rw [hreg_k] at h; cases h⟩
    have : (k + 1) * L = k * L + L := by ring
    unfold Blast; omega
  · have hk1 : 1 ≤ k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.zero_mul, List.take_zero, hroot] at hnr_k; cases hnr_k
    obtain ⟨_, hact_sub⟩ := last_piece_sub_le_Blast hL hb hbal hk1 hkL (hreg_lt (k - 1) (by omega)) hnr_k
    obtain ⟨sa, hsa, hmx⟩ := hact_sub st
    have hsplit_z : z.take (k * L) ++ z.drop (k * L) = z := List.take_append_drop _ _
    have hdrop_node : z.drop (k * L) ∈ nodes sa :=
      (mem_nodes_of_sub hsa).1 (by rwa [hsplit_z])
    have hlen : z.length ≤ k * L + Blast L b := by
      have h1 := length_lt_mx_of_mem_nodes hdrop_node
      rw [List.length_drop] at h1; omega
    refine ⟨hlen, fun _ => ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold lC
    split_ifs
    · simp [hMl0]
    · rw [hsa]; exact hlC_bdd sa hmx _ _ hdrop_node

/-- Shell-vector shortening difference bound at any regular root `r` along `z` (`¬ (a <+: z)`). -/
private lemma shell_z5_sum_le (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {σ r_eff : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hr_le : r_eff ≤ 2)
    (hsand_w : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| < r_eff / 8)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ} {st σs : Pos n → Bool}
    {a r : Pos n} {w : ℂ}
    (hov_dvd : L ∣ a.length)
    (hr_reg : isRegOf L b T0 (stoppedFn L b T0 W θ) r = true)
    (hnot_ar : ¬ (a <+: r))
    (hz5_est : ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv (some (a, pN n)) u →
      ‖z4f L b T0 (stoppedFn L b T0 W θ) st (some (a, pN n)) σs w u -
          (tf (promAt T0 st) σs (some (a, pN n)) u : ℂ)‖ ≤
        |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
          ∑ y ∈ (stopSet L b T0 W θ).filter (fun y => u <+: y),
            dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ))) :
    let stopped := stoppedFn L b T0 W θ
    let S := stopSet L b T0 W θ
    let ov := some (a, pN n)
    ∑ s : ShellIx n L,
      ‖z4f L b T0 stopped st ov σs w (r ++ s.1) - (tf (promAt T0 st) σs ov (r ++ s.1) : ℂ)‖ ≤
      2 * ∑ y ∈ S.filter (fun y => r <+: y ∧ r.length + L ≤ y.length),
        dpow n ((1 - σ) * ((y.length - (r.length + L) : ℕ) : ℝ)) := by
  intro stopped S ov
  have hr_reg0 := ((isRegOf_stoppedFn_iff L b T0 W θ r).1 hr_reg).1
  obtain ⟨hr_dvd, _, _, _, _⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl r .regular ((mem_regRootsT0_iff L b T0 r).1 hr_reg0)
  have hr_ne : r ≠ a := fun h => hnot_ar (h ▸ List.prefix_rfl)
  have hr_nb : NotBelowOv ov r := fun a' pa' h ⟨ha'r, _⟩ => by
    dsimp only [ov] at h; cases h; exact hnot_ar ha'r
  have hw_le2 : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| ≤ 2 := by linarith
  have hterm : ∀ s : ShellIx n L,
      ‖z4f L b T0 stopped st ov σs w (r ++ s.1) - (tf (promAt T0 st) σs ov (r ++ s.1) : ℂ)‖ ≤
        2 * ∑ y ∈ S.filter (fun y => r ++ s.1 <+: y),
          dpow n ((1 - σ) * ((y.length - (r.length + L) : ℕ) : ℝ)) := by
    intro s
    have hnonneg : 0 ≤ 2 * ∑ y ∈ S.filter (fun y => r ++ s.1 <+: y),
        dpow n ((1 - σ) * ((y.length - (r.length + L) : ℕ) : ℝ)) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => dpow_nonneg n _)
    by_cases hua : r ++ s.1 = a
    · obtain ⟨_, h0_all⟩ := shell_prefix_mn_of_isReg hL hb hr_reg s.2
      obtain ⟨su, hsu, _⟩ := h0_all _ le_rfl
      rw [List.take_length] at hsu
      have hprom := sub_promAt_of_prefix_mn_ge_two (r ++ s.1) T0 st su hsu fun j hj u' hu' => by
        obtain ⟨w', hw', hmn'⟩ := h0_all j hj.le; rw [hu'] at hw'; cases hw'; omega
      rw [hua] at hprom ⊢
      have htf : tf (promAt T0 st) σs ov a = pN n := tvO_self hprom
      rw [z4f_eq_pa_of_eq_a, htf, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
    · have hunb : NotBelowOv ov (r ++ s.1) :=
        notBelowOv_shell hL hr_nb (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hr_ne)
          hr_dvd s.2 (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hov_dvd)
      by_cases hreg_u : r ++ s.1 ∈ regRootsT0 L b T0
      · have hreach_u := isReached_shell_child hL hr_reg s.2 hreg_u
        have hz5 := hz5_est (r ++ s.1) hreg_u hreach_u hunb
        rw [List.length_append, s.2] at hz5
        have hsum_le : ∑ y ∈ S.filter (fun y => r ++ s.1 <+: y),
            dpow n ((1 - σ / 4) * ((y.length - (r.length + L) : ℕ) : ℝ)) ≤
            ∑ y ∈ S.filter (fun y => r ++ s.1 <+: y),
              dpow n ((1 - σ) * ((y.length - (r.length + L) : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun y _ =>
            dpow_antitone hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        exact hz5.trans (mul_le_mul hw_le2 hsum_le (Finset.sum_nonneg fun _ _ => dpow_nonneg n _) (by norm_num))
      · rw [z4f_eq_f0_of_not_regRoot hL hb hbal hr_reg s.2 hreg_u hunb
          (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hua), sub_self, norm_zero]
        exact hnonneg
  calc ∑ s : ShellIx n L, _
      ≤ ∑ s : ShellIx n L, 2 * ∑ y ∈ S.filter (fun y => r ++ s.1 <+: y),
          dpow n ((1 - σ) * ((y.length - (r.length + L) : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun s _ => hterm s
    _ = 2 * ∑ s : ShellIx n L, ∑ y ∈ S.filter (fun y => r ++ s.1 <+: y),
          dpow n ((1 - σ) * ((y.length - (r.length + L) : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 2 * ∑ y ∈ S.filter (fun y => r <+: y ∧ r.length + L ≤ y.length),
          dpow n ((1 - σ) * ((y.length - (r.length + L) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_shell_stopSet_le S r _ fun y => dpow_nonneg n _) (by norm_num)

/-- Shell-vector switch difference bound at any regular root `r` (`¬ (a <+: r)`). -/
private lemma shell_sw1_sum_le (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L)
    {σ C_sw1 : ℝ} (hσ : 0 < σ) (hCsw1 : 0 ≤ C_sw1)
    {T0 : PTree n} {W θ : Pos n → ℝ} {st σs : Pos n → Bool} {a r : Pos n} {w : ℂ}
    {m : ℕ} (halen : a.length = m * L)
    (hr_reg : isRegOf L b T0 (stoppedFn L b T0 W θ) r = true)
    (hnot_ar : ¬ (a <+: r))
    (hsw1 : ∀ j ≤ m,
      ‖z4f L b T0 (stoppedFn L b T0 W θ) st (some (a, pN n)) σs w (a.take (j * L)) -
          z4f L b T0 (stoppedFn L b T0 W θ) st none σs w (a.take (j * L))‖ ≤
        C_sw1 * dpow n ((1 - 3 * σ / 8) * (((m - j) * L : ℕ) : ℝ))) :
    let stopped := stoppedFn L b T0 W θ
    let ov := some (a, pN n)
    ∑ s : ShellIx n L,
      ‖z4f L b T0 stopped st ov σs w (r ++ s.1) - z4f L b T0 stopped st none σs w (r ++ s.1)‖ ≤
      if r <+: a then C_sw1 * dpow n ((1 - σ) * ((a.length - (r.length + L) : ℕ) : ℝ)) else 0 := by
  intro stopped ov
  have hr_reg0 := ((isRegOf_stoppedFn_iff L b T0 W θ r).1 hr_reg).1
  obtain ⟨⟨j, hjlen⟩, _, _, _, _⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl r .regular ((mem_regRootsT0_iff L b T0 r).1 hr_reg0)
  by_cases hra : r <+: a
  · rw [if_pos hra]
    have hlt_a : r.length < a.length :=
      lt_of_le_of_ne hra.length_le (fun h => hnot_ar (hra.eq_of_length h ▸ List.prefix_rfl))
    have hjm : j < m := by rw [hjlen, halen] at hlt_a; nlinarith
    have hr_eq : r = a.take (j * L) := by
      have := prefix_take_eq hra; rw [hjlen, mul_comm] at this; exact this.symm
    have htake_a : a.take ((j + 1) * L) = r ++ (a.take ((j + 1) * L)).drop (j * L) := by
      have hle : j * L ≤ (j + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ j)
      conv_lhs => rw [← List.take_append_drop (j * L) (a.take ((j + 1) * L))]
      rw [List.take_take, min_eq_left hle, ← hr_eq]
    have hsaL : ((a.take ((j + 1) * L)).drop (j * L)).length = L := by
      rw [List.length_drop, List.length_take, halen,
        min_eq_left (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hjm)),
        Nat.succ_mul, Nat.add_sub_cancel_left]
    let s_a : ShellIx n L := ⟨(a.take ((j + 1) * L)).drop (j * L), hsaL⟩
    have hr_sa : r ++ s_a.1 = a.take ((j + 1) * L) := htake_a.symm
    rw [Finset.sum_eq_single s_a]
    · rw [hr_sa]
      have h1 := hsw1 (j + 1) (Nat.succ_le_of_lt hjm)
      have hlen_eq : (m - (j + 1)) * L = a.length - (r.length + L) := by
        rw [halen, hjlen, Nat.sub_mul, show L * j + L = (j + 1) * L by ring]
      rw [hlen_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (dpow_antitone hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) hCsw1)
    · intro s _ hsne
      have h1 : ¬ (r ++ s.1 <+: a) := by
        intro hpre; apply hsne; apply Subtype.ext
        have heq : r ++ s.1 = a.take ((j + 1) * L) := by
          have := prefix_take_eq hpre
          rw [List.length_append, hjlen, s.2, show L * j + L = (j + 1) * L by ring] at this
          exact this.symm
        rw [← hr_sa] at heq; exact List.append_cancel_left heq
      have h2 : ¬ (a <+: r ++ s.1) := by
        intro hpre
        have hlen := hpre.length_le
        rw [List.length_append, hjlen, s.2, halen] at hlen
        have hj1 : j + 1 = m := by nlinarith
        have heq : a = r ++ s.1 := hpre.eq_of_length (by
          rw [List.length_append, hjlen, s.2, halen, ← hj1]; ring)
        exact h1 (heq ▸ List.prefix_rfl)
      rw [z4f_eq_of_incomp_ov h1 h2, sub_self, norm_zero]
    · intro h; exact absurd (Finset.mem_univ s_a) h
  · rw [if_neg hra]
    refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
    have h1 : ¬ (r ++ s.1 <+: a) := fun h => hra ((List.prefix_append r s.1).trans h)
    have h2 : ¬ (a <+: r ++ s.1) := by
      intro hpre
      have hlen := hpre.length_le
      rw [List.length_append, hjlen, s.2, halen] at hlen
      by_cases hle : m ≤ j
      · have hal : a.length ≤ r.length := by rw [halen, hjlen]; nlinarith
        have har : a <+: r := by
          have h := prefix_take_eq hpre
          rw [List.take_append_of_le_length hal] at h
          rw [← h]; exact List.take_prefix _ _
        exact hnot_ar har
      · have hj1 : m = j + 1 := by nlinarith
        have heq : a = r ++ s.1 := hpre.eq_of_length (by
          rw [List.length_append, hjlen, s.2, halen, hj1]; ring)
        exact hra (heq ▸ List.prefix_append r s.1)
    rw [z4f_eq_of_incomp_ov h1 h2, sub_self, norm_zero]

/-- Shell-vector `∇_q` bound for BOTH `z4f` and `f⁰` at any regular root `r` (`ov' ∈ {none, ov}`). -/
private lemma shell_q_sum_le (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {σ r_eff C_z7 : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hr : 0 < r_eff) (hr_le : r_eff ≤ 2) (hCz7 : 0 ≤ C_z7)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ}
    {st σs : Pos n → Bool} {ov' : Option (Pos n × ℝ)} {q r : Pos n} {w : ℂ}
    (hq_leaf : q ∈ leaves (shortAt b T0 (stoppedFn L b T0 W θ)))
    (hr_reg : isRegOf L b T0 (stoppedFn L b T0 W θ) r = true)
    (hr_nb : NotBelowOv ov' r) (hr_ne : ∀ a pa, ov' = some (a, pa) → r ≠ a)
    (hov_dvd : ∀ a pa, ov' = some (a, pa) → L ∣ a.length)
    (hball : ∀ st' : Pos n → Bool,
      (fun s : ShellIx n L => (tf (promAt T0 st') σs ov' (r ++ s.1) : ℂ)) ∈ ball (neut n L) (r_eff / 2) ∧
      (fun s : ShellIx n L => z4f L b T0 (stoppedFn L b T0 W θ) st' ov' σs w (r ++ s.1)) ∈ ball (neut n L) (r_eff / 2))
    (hZ7 : ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv ov' u → u <+: q →
      ‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0 W θ) st' ov' σs w u) st q‖ +
        ‖nablaQ (fun st' => (tf (promAt T0 st') σs ov' u : ℂ)) st q‖ ≤
          C_z7 * dpow n ((1 - σ) * (unionLenFrom u [q] : ℝ))) :
    let stopped := stoppedFn L b T0 W θ
    let st₁ := Function.update st q true
    let st₀ := Function.update st q false
    let C_q1 : ℝ := max C_z7 (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b))
    (∑ s : ShellIx n L, ‖z4f L b T0 stopped st₁ ov' σs w (r ++ s.1) -
        z4f L b T0 stopped st₀ ov' σs w (r ++ s.1)‖ ≤
      if r <+: q then C_q1 * dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) else 0) ∧
    (∑ s : ShellIx n L, ‖(tf (promAt T0 st₁) σs ov' (r ++ s.1) : ℂ) -
        (tf (promAt T0 st₀) σs ov' (r ++ s.1) : ℂ)‖ ≤
      if r <+: q then C_q1 * dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) else 0) := by
  intro stopped st₁ st₀ C_q1
  have hr_reg0 := ((isRegOf_stoppedFn_iff L b T0 W θ r).1 hr_reg).1
  obtain ⟨hr_dvd, _, _, _, _⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl r .regular ((mem_regRootsT0_iff L b T0 r).1 hr_reg0)
  by_cases hrq : r <+: q
  · rw [if_pos hrq]
    obtain ⟨_, sv', hsv', hmn'⟩ := shortAt_prefix_mn_of_isReg hL hb hr_reg
    have hq_eq : r ++ q.drop r.length = q := by obtain ⟨t, rfl⟩ := hrq; simp
    have hdrop_leaf : q.drop r.length ∈ leaves sv' := (mem_leaves_of_sub hsv').1 (by rwa [hq_eq])
    have hq_ge : r.length + L ≤ q.length := by
      have h1 := mn_le_length_of_mem_leaves sv' _ hdrop_leaf
      rw [List.length_drop] at h1; have := hrq.length_le; omega
    have htake_q : q.take (r.length + L) = r ++ (q.take (r.length + L)).drop r.length := by
      conv_lhs => rw [← List.take_append_drop r.length (q.take (r.length + L))]
      rw [List.take_take, min_eq_left (Nat.le_add_right _ _), prefix_take_eq hrq]
    have hsqL : ((q.take (r.length + L)).drop r.length).length = L := by
      rw [List.length_drop, List.length_take, min_eq_left hq_ge, Nat.add_sub_cancel_left]
    let s_q : ShellIx n L := ⟨(q.take (r.length + L)).drop r.length, hsqL⟩
    have hr_sq : r ++ s_q.1 = q.take (r.length + L) := htake_q.symm
    have hnot_q : ∀ s : ShellIx n L, s ≠ s_q → ¬ (r ++ s.1 <+: q) := by
      intro s hsne hpre; apply hsne; apply Subtype.ext
      have heq : r ++ s.1 = q.take (r.length + L) := by
        have := prefix_take_eq hpre; rw [List.length_append, s.2] at this; exact this.symm
      rw [← hr_sq] at heq; exact List.append_cancel_left heq
    have huq : r ++ s_q.1 <+: q := by rw [hr_sq]; exact List.take_prefix _ _
    have hunb : NotBelowOv ov' (r ++ s_q.1) := notBelowOv_shell hL hr_nb hr_ne hr_dvd s_q.2 hov_dvd
    have hsingle : ‖z4f L b T0 stopped st₁ ov' σs w (r ++ s_q.1) -
          z4f L b T0 stopped st₀ ov' σs w (r ++ s_q.1)‖ ≤
        C_q1 * dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) ∧
      ‖(tf (promAt T0 st₁) σs ov' (r ++ s_q.1) : ℂ) -
          (tf (promAt T0 st₀) σs ov' (r ++ s_q.1) : ℂ)‖ ≤
        C_q1 * dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) := by
      have hdp0 := dpow_nonneg n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ))
      by_cases hreg_u : r ++ s_q.1 ∈ regRootsT0 L b T0
      · have hreach_u := isReached_shell_child hL hr_reg s_q.2 hreg_u
        have hz := hZ7 (r ++ s_q.1) hreg_u hreach_u hunb huq
        rw [unionLenFrom_singleton huq, List.length_append, s_q.2] at hz
        have hle : C_z7 ≤ C_q1 := le_max_left _ _
        exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans
            (hz.trans (mul_le_mul_of_nonneg_right hle hdp0)),
          (le_add_of_nonneg_left (norm_nonneg _)).trans
            (hz.trans (mul_le_mul_of_nonneg_right hle hdp0))⟩
      · obtain ⟨⟨su0, hsu0, hmx0⟩, hsh_eq, _⟩ :=
          actT_sub_eq_promAt_sub_of_last (st := st) hL hb hbal hr_reg s_q.2 hreg_u
        have hsh_sub : (shortAt b T0 stopped).sub (r ++ s_q.1) = some su0 := hsh_eq.trans hsu0
        have huq_eq : r ++ s_q.1 ++ q.drop (r ++ s_q.1).length = q := by
          obtain ⟨t, ht⟩ := huq; rw [← ht]; simp
        have hdrop_u : q.drop (r ++ s_q.1).length ∈ leaves su0 :=
          (mem_leaves_of_sub hsh_sub).1 (by rwa [huq_eq])
        have hlen_le : q.length - (r.length + L) ≤ Blast L b := by
          have := length_le_mx_of_mem_leaves hdrop_u
          rw [List.length_drop, List.length_append, s_q.2] at this; omega
        have hdp_shift : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (Blast L b) *
            dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) := by
          simpa [dpow_zero] using dpow_shift_le (n := n) hd (α := 1 - σ) (by linarith) (by linarith)
            (a := q.length - (r.length + L)) (b := 0) (C := Blast L b) (by omega)
        have h2_le : 2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b) ≤ C_q1 := le_max_right _ _
        have hb1 := hball st₁; have hb0 := hball st₀
        constructor
        · have h1 := hb1.2; rw [mem_ball, dist_pi_lt_iff (by linarith)] at h1
          have h0 := hb0.2; rw [mem_ball, dist_pi_lt_iff (by linarith)] at h0
          have hs1 := h1 s_q; rw [dist_eq_norm] at hs1
          have hs0 := h0 s_q; rw [dist_eq_norm] at hs0
          have htri : ‖z4f L b T0 stopped st₁ ov' σs w (r ++ s_q.1) -
              z4f L b T0 stopped st₀ ov' σs w (r ++ s_q.1)‖ ≤ 2 := by
            have := norm_sub_le (z4f L b T0 stopped st₁ ov' σs w (r ++ s_q.1) - neut n L s_q)
              (z4f L b T0 stopped st₀ ov' σs w (r ++ s_q.1) - neut n L s_q)
            have hsimp : (z4f L b T0 stopped st₁ ov' σs w (r ++ s_q.1) - neut n L s_q) -
                (z4f L b T0 stopped st₀ ov' σs w (r ++ s_q.1) - neut n L s_q) =
                z4f L b T0 stopped st₁ ov' σs w (r ++ s_q.1) -
                  z4f L b T0 stopped st₀ ov' σs w (r ++ s_q.1) := by ring
            rw [hsimp] at this; linarith
          calc _ ≤ 2 * 1 := by linarith
            _ ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ (Blast L b) *
                  dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left hdp_shift (by norm_num)
            _ = (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) *
                  dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) := by ring
            _ ≤ C_q1 * dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right h2_le hdp0
        · have h1 := hb1.1; rw [mem_ball, dist_pi_lt_iff (by linarith)] at h1
          have h0 := hb0.1; rw [mem_ball, dist_pi_lt_iff (by linarith)] at h0
          have hs1 := h1 s_q; rw [dist_eq_norm] at hs1
          have hs0 := h0 s_q; rw [dist_eq_norm] at hs0
          have htri : ‖(tf (promAt T0 st₁) σs ov' (r ++ s_q.1) : ℂ) -
              (tf (promAt T0 st₀) σs ov' (r ++ s_q.1) : ℂ)‖ ≤ 2 := by
            have := norm_sub_le ((tf (promAt T0 st₁) σs ov' (r ++ s_q.1) : ℂ) - neut n L s_q)
              ((tf (promAt T0 st₀) σs ov' (r ++ s_q.1) : ℂ) - neut n L s_q)
            have hsimp : ((tf (promAt T0 st₁) σs ov' (r ++ s_q.1) : ℂ) - neut n L s_q) -
                ((tf (promAt T0 st₀) σs ov' (r ++ s_q.1) : ℂ) - neut n L s_q) =
                (tf (promAt T0 st₁) σs ov' (r ++ s_q.1) : ℂ) -
                  (tf (promAt T0 st₀) σs ov' (r ++ s_q.1) : ℂ) := by ring
            rw [hsimp] at this; linarith
          calc _ ≤ 2 * 1 := by linarith
            _ ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ (Blast L b) *
                  dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left hdp_shift (by norm_num)
            _ = (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) *
                  dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) := by ring
            _ ≤ C_q1 * dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right h2_le hdp0
    constructor
    · rw [Finset.sum_eq_single s_q]
      · exact hsingle.1
      · intro s _ hsne
        have heq := (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := ov')
          hr_reg s.2 hr_nb hr_ne hov_dvd (hnot_q s hsne)).1
        rw [heq, sub_self, norm_zero]
      · intro h; exact absurd (Finset.mem_univ s_q) h
    · rw [Finset.sum_eq_single s_q]
      · exact hsingle.2
      · intro s _ hsne
        have heq := (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := ov')
          hr_reg s.2 hr_nb hr_ne hov_dvd (hnot_q s hsne)).2
        rw [heq, sub_self, norm_zero]
      · intro h; exact absurd (Finset.mem_univ s_q) h
  · rw [if_neg hrq]
    constructor
    · refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
      have heq := (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := ov')
        hr_reg s.2 hr_nb hr_ne hov_dvd (fun h => hrq ((List.prefix_append r s.1).trans h))).1
      rw [heq, sub_self, norm_zero]
    · refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
      have heq := (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := ov')
        hr_reg s.2 hr_nb hr_ne hov_dvd (fun h => hrq ((List.prefix_append r s.1).trans h))).2
      rw [heq, sub_self, norm_zero]

/-- Shell-vector mixed shortening-and-terminal sum bound at regular root `r` (`¬ (a <+: r)`). -/
private lemma shell_mixed_z5_sum_le {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {σ C_z7 : ℝ} (hCz7 : 0 ≤ C_z7)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ}
    {st σs : Pos n → Bool} {a q r : Pos n} {w : ℂ}
    (hq_leaf : q ∈ leaves (shortAt b T0 (stoppedFn L b T0 W θ)))
    (hov_dvd : L ∣ a.length)
    (hr_reg : isRegOf L b T0 (stoppedFn L b T0 W θ) r = true)
    (hnot_ar : ¬ (a <+: r))
    (hZ7_2 : ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv (some (a, pN n)) u → u <+: q →
      ‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w u -
          (tf (promAt T0 st') σs (some (a, pN n)) u : ℂ)) st q‖ ≤
        C_z7 * ∑ y ∈ (stopSet L b T0 W θ).filter (fun y => u <+: y),
          dpow n ((1 - σ) * (unionLenFrom u [q, y] : ℝ))) :
    let stopped := stoppedFn L b T0 W θ
    let S := stopSet L b T0 W θ
    let ov := some (a, pN n)
    let st₁ := Function.update st q true
    let st₀ := Function.update st q false
    ∑ s : ShellIx n L,
      ‖(z4f L b T0 stopped st₁ ov σs w (r ++ s.1) - (tf (promAt T0 st₁) σs ov (r ++ s.1) : ℂ)) -
        (z4f L b T0 stopped st₀ ov σs w (r ++ s.1) - (tf (promAt T0 st₀) σs ov (r ++ s.1) : ℂ))‖ ≤
      if r <+: q then
        C_z7 * ∑ y ∈ S.filter (fun y => q.take (r.length + L) <+: y),
          dpow n ((1 - σ) * (unionLenFrom (q.take (r.length + L)) [q, y] : ℝ))
      else 0 := by
  intro stopped S ov st₁ st₀
  have hr_reg0 := ((isRegOf_stoppedFn_iff L b T0 W θ r).1 hr_reg).1
  obtain ⟨hr_dvd, _, _, _, _⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl r .regular ((mem_regRootsT0_iff L b T0 r).1 hr_reg0)
  have hr_ne : r ≠ a := fun h => hnot_ar (h ▸ List.prefix_rfl)
  have hr_nb : NotBelowOv ov r := fun a' pa' h ⟨ha'r, _⟩ => by
    dsimp only [ov] at h; cases h; exact hnot_ar ha'r
  have hov_dvd' : ∀ a' pa', ov = some (a', pa') → L ∣ a'.length := fun a' pa' h => by
    dsimp only [ov] at h; cases h; exact hov_dvd
  by_cases hrq : r <+: q
  · rw [if_pos hrq]
    obtain ⟨_, sv', hsv', hmn'⟩ := shortAt_prefix_mn_of_isReg hL hb hr_reg
    have hq_eq : r ++ q.drop r.length = q := by obtain ⟨t, rfl⟩ := hrq; simp
    have hdrop_leaf : q.drop r.length ∈ leaves sv' := (mem_leaves_of_sub hsv').1 (by rwa [hq_eq])
    have hq_ge : r.length + L ≤ q.length := by
      have h1 := mn_le_length_of_mem_leaves sv' _ hdrop_leaf
      rw [List.length_drop] at h1; have := hrq.length_le; omega
    have htake_q : q.take (r.length + L) = r ++ (q.take (r.length + L)).drop r.length := by
      conv_lhs => rw [← List.take_append_drop r.length (q.take (r.length + L))]
      rw [List.take_take, min_eq_left (Nat.le_add_right _ _), prefix_take_eq hrq]
    have hsqL : ((q.take (r.length + L)).drop r.length).length = L := by
      rw [List.length_drop, List.length_take, min_eq_left hq_ge, Nat.add_sub_cancel_left]
    let s_q : ShellIx n L := ⟨(q.take (r.length + L)).drop r.length, hsqL⟩
    have hr_sq : r ++ s_q.1 = q.take (r.length + L) := htake_q.symm
    have hnot_q : ∀ s : ShellIx n L, s ≠ s_q → ¬ (r ++ s.1 <+: q) := by
      intro s hsne hpre; apply hsne; apply Subtype.ext
      have heq : r ++ s.1 = q.take (r.length + L) := by
        have := prefix_take_eq hpre; rw [List.length_append, s.2] at this; exact this.symm
      rw [← hr_sq] at heq; exact List.append_cancel_left heq
    rw [Finset.sum_eq_single s_q]
    · have hunb : NotBelowOv ov (r ++ s_q.1) :=
        notBelowOv_shell hL hr_nb (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hr_ne)
          hr_dvd s_q.2 hov_dvd'
      have hnonneg : 0 ≤ C_z7 * ∑ y ∈ S.filter (fun y => q.take (r.length + L) <+: y),
          dpow n ((1 - σ) * (unionLenFrom (q.take (r.length + L)) [q, y] : ℝ)) :=
        mul_nonneg hCz7 (Finset.sum_nonneg fun y _ => dpow_nonneg n _)
      by_cases hua : r ++ s_q.1 = a
      · obtain ⟨_, h0_all⟩ := shell_prefix_mn_of_isReg hL hb hr_reg s_q.2
        obtain ⟨su, hsu, _⟩ := h0_all _ le_rfl
        rw [List.take_length] at hsu
        have htf_a : ∀ st' : Pos n → Bool, tf (promAt T0 st') σs ov a = pN n := fun st' => by
          have hprom := sub_promAt_of_prefix_mn_ge_two (r ++ s_q.1) T0 st' su hsu fun j hj u' hu' => by
            obtain ⟨w', hw', hmn'⟩ := h0_all j hj.le; rw [hu'] at hw'; cases hw'; omega
          rw [hua] at hprom; exact tvO_self hprom
        rw [hua, z4f_eq_pa_of_eq_a, z4f_eq_pa_of_eq_a, htf_a st₁, htf_a st₀]
        simp [hnonneg]
      · by_cases hreg_u : r ++ s_q.1 ∈ regRootsT0 L b T0
        · have hreach_u := isReached_shell_child hL hr_reg s_q.2 hreg_u
          have huq : r ++ s_q.1 <+: q := by rw [hr_sq]; exact List.take_prefix _ _
          have hz := hZ7_2 (r ++ s_q.1) hreg_u hreach_u hunb huq
          rw [hr_sq] at hz; simpa [nablaQ, st₁, st₀, hr_sq] using hz
        · have h1 := z4f_eq_f0_of_not_regRoot (st := st₁) (σs := σs) (w := w) hL hb hbal hr_reg s_q.2 hreg_u hunb
            (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hua)
          have h0 := z4f_eq_f0_of_not_regRoot (st := st₀) (σs := σs) (w := w) hL hb hbal hr_reg s_q.2 hreg_u hunb
            (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hua)
          rw [h1, h0, sub_self, sub_self, sub_self, norm_zero]
          exact hnonneg
    · intro s _ hsne
      have heq := z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := ov)
        hr_reg s.2 hr_nb (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hr_ne)
        hov_dvd' (hnot_q s hsne)
      rw [heq.1, heq.2, sub_self, norm_zero]
    · intro h; exact absurd (Finset.mem_univ s_q) h
  · rw [if_neg hrq]
    refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
    have heq := z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := ov)
      hr_reg s.2 hr_nb (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hr_ne)
      hov_dvd' (fun h => hrq ((List.prefix_append r s.1).trans h))
    rw [heq.1, heq.2, sub_self, norm_zero]

/-- Shell-vector mixed switch-and-terminal sum bound at regular root `r` (`¬ (a <+: r)`). -/
private lemma shell_mixed_sw_sum_le {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {σ C_sw2 : ℝ}
    {T0 : PTree n} {W θ : Pos n → ℝ}
    {st σs : Pos n → Bool} {a q r : Pos n} {w : ℂ} {m : ℕ}
    (hq_leaf : q ∈ leaves (shortAt b T0 (stoppedFn L b T0 W θ)))
    (halen : a.length = m * L)
    (hr_reg : isRegOf L b T0 (stoppedFn L b T0 W θ) r = true)
    (hnot_ar : ¬ (a <+: r))
    (hsw2 : ∀ j ≤ m, a.take (j * L) <+: q →
      ‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w (a.take (j * L)) -
          z4f L b T0 (stoppedFn L b T0 W θ) st' none σs w (a.take (j * L))) st q‖ ≤
        C_sw2 * dpow n ((1 - σ) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ))) :
    let stopped := stoppedFn L b T0 W θ
    let ov := some (a, pN n)
    let st₁ := Function.update st q true
    let st₀ := Function.update st q false
    ∑ s : ShellIx n L,
      ‖(z4f L b T0 stopped st₁ ov σs w (r ++ s.1) - z4f L b T0 stopped st₁ none σs w (r ++ s.1)) -
        (z4f L b T0 stopped st₀ ov σs w (r ++ s.1) - z4f L b T0 stopped st₀ none σs w (r ++ s.1))‖ ≤
      if r <+: a ∧ r <+: q ∧ a.take (r.length + L) = q.take (r.length + L) then
        C_sw2 * dpow n ((1 - σ) * (unionLenFrom (a.take (r.length + L)) [a, q] : ℝ))
      else 0 := by
  intro stopped ov st₁ st₀
  have hr_reg0 := ((isRegOf_stoppedFn_iff L b T0 W θ r).1 hr_reg).1
  obtain ⟨⟨j, hjlen⟩, _, _, _, _⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl r .regular ((mem_regRootsT0_iff L b T0 r).1 hr_reg0)
  have hr_ne : r ≠ a := fun h => hnot_ar (h ▸ List.prefix_rfl)
  have hr_nb : NotBelowOv ov r := fun a' pa' h ⟨ha'r, _⟩ => by
    dsimp only [ov] at h; cases h; exact hnot_ar ha'r
  have hov_dvd' : ∀ a' pa', ov = some (a', pa') → L ∣ a'.length := fun a' pa' h => by
    dsimp only [ov] at h; cases h; exact ⟨m, by rw [halen, mul_comm]⟩
  by_cases hra : r <+: a
  · have hlt_a : r.length < a.length :=
      lt_of_le_of_ne hra.length_le (fun h => hnot_ar (hra.eq_of_length h ▸ List.prefix_rfl))
    have hjm : j < m := by rw [hjlen, halen] at hlt_a; nlinarith
    have hr_eq : r = a.take (j * L) := by
      have := prefix_take_eq hra; rw [hjlen, mul_comm] at this; exact this.symm
    have hmul_j : r.length + L = (j + 1) * L := by rw [hjlen]; ring
    by_cases hrq : r <+: q
    · obtain ⟨s_a, s_q, hr_sa, hr_sq, hq_ge, hincomp_a, hnotpre_q⟩ :=
        switch_step_geom hL hb hq_leaf halen hjm (hr_eq ▸ hr_reg) (hr_eq ▸ hrq)
      rw [← hr_eq] at hr_sa hr_sq hincomp_a hnotpre_q
      by_cases hsame : a.take (r.length + L) = q.take (r.length + L)
      · rw [if_pos ⟨hra, hrq, hsame⟩]
        rw [Finset.sum_eq_single s_a]
        · have hq_succ : a.take ((j + 1) * L) <+: q := by
            rw [← hmul_j, hsame]; exact List.take_prefix _ _
          have h1 := hsw2 (j + 1) (Nat.succ_le_of_lt hjm) hq_succ
          rw [hr_sa, hmul_j]; exact h1
        · intro s _ hsne
          obtain ⟨h1, h2⟩ := hincomp_a s hsne
          rw [z4f_eq_of_incomp_ov h1 h2, z4f_eq_of_incomp_ov h1 h2, sub_self, sub_self, sub_self, norm_zero]
        · intro h; exact absurd (Finset.mem_univ s_a) h
      · rw [if_neg (by tauto)]
        have hsq_ne : s_a ≠ s_q := by
          intro heq; apply hsame; rw [hmul_j, ← hr_sa, heq, hr_sq]
        refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
        by_cases hsa : s = s_a
        · rw [hsa]
          have hnq := hnotpre_q s_a hsq_ne
          have heq1 := (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := ov)
            hr_reg s_a.2 hr_nb (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hr_ne)
            hov_dvd' hnq).1
          have heq2 := (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := none)
            hr_reg s_a.2 (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) hnq).1
          rw [heq1, heq2, sub_self, norm_zero]
        · obtain ⟨h1, h2⟩ := hincomp_a s hsa
          rw [z4f_eq_of_incomp_ov h1 h2, z4f_eq_of_incomp_ov h1 h2, sub_self, sub_self, sub_self, norm_zero]
    · rw [if_neg (by tauto)]
      refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
      have hnq : ¬ (r ++ s.1 <+: q) := fun h => hrq ((List.prefix_append r s.1).trans h)
      have heq1 := (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := ov)
        hr_reg s.2 hr_nb (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hr_ne)
        hov_dvd' hnq).1
      have heq2 := (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := none)
        hr_reg s.2 (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) hnq).1
      rw [heq1, heq2, sub_self, norm_zero]
  · rw [if_neg (by tauto)]
    refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
    have h1 : ¬ (r ++ s.1 <+: a) := fun h => hra ((List.prefix_append r s.1).trans h)
    have h2 : ¬ (a <+: r ++ s.1) := by
      intro hpre
      have hlen := hpre.length_le
      rw [List.length_append, hjlen, s.2, halen] at hlen
      by_cases hle : m ≤ j
      · have hal : a.length ≤ r.length := by rw [halen, hjlen]; nlinarith
        have har : a <+: r := by
          have h := prefix_take_eq hpre; rw [List.take_append_of_le_length hal] at h
          rw [← h]; exact List.take_prefix _ _
        exact hnot_ar har
      · have hj1 : m = j + 1 := by nlinarith
        have heq : a = r ++ s.1 := hpre.eq_of_length (by
          rw [List.length_append, hjlen, s.2, halen, hj1]; ring)
        exact hra (heq ▸ List.prefix_append r s.1)
    rw [z4f_eq_of_incomp_ov h1 h2, z4f_eq_of_incomp_ov h1 h2, sub_self, sub_self, sub_self, norm_zero]

/-! ### Case `(c)` individual bounds (1)–(6) for `¬ (a <+: z)` -/

/-- Case `(c)` bound (1): `‖z4C ov w z‖ ≤ C₁ d^{-(1-ε)|[z]|}` (`¬ (a <+: z)`). -/
private lemma caseC_bound1 (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {ε σ r_eff M M_last : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hσ1 : σ < 1) (hσε : σ ≤ ε)
    (hr : 0 < r_eff) (hM0 : 0 ≤ M) (hMl0 : 0 ≤ M_last)
    (hlC_bdd : ∀ s : PTree n, s.mx ≤ Blast L b → ∀ (σs : Pos n → Bool) (γ : Pos n),
      γ ∈ nodes s → |lastC s σs γ| ≤ M_last)
    (hblkA : ∀ (τ : Pos n → Bool) (s : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) (ball (neut n L) r_eff) ∧
      (∀ x ∈ ball (neut n L) r_eff, ‖blkA (𝕜 := ℂ) L (extV x) τ s‖ ≤ dpow n ((1 - σ) * (L : ℝ))) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) x‖ ≤ M)
    (hblkC : ∀ (τ : Pos n → Bool) (γ : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) (ball (neut n L) r_eff) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) x‖ ≤ M)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ} {st σs : Pos n → Bool} {σu : Bool}
    {a z : Pos n} {w : ℂ}
    (hroot : isRegOf L b T0 (stoppedFn L b T0 W θ) [] = true)
    (hnot_az : ¬ (a <+: z))
    (hball : ∀ v : Pos n, isRegOf L b T0 (stoppedFn L b T0 W θ) v = true →
      NotBelowOv (some (a, pN n)) v → v ≠ a →
      (fun s : ShellIx n L => z4f L b T0 (stoppedFn L b T0 W θ) st (some (a, pN n)) σs w (v ++ s.1)) ∈
        ball (neut n L) (r_eff / 2)) :
    let stopped := stoppedFn L b T0 W θ
    let ov := some (a, pN n)
    let U_tail := max 1 (max M M_last)
    ‖z4C L b T0 stopped st ov σu σs w z‖ ≤
      (U_tail * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) * dpow n ((1 - ε) * (unionLen [z] : ℝ)) := by
  intro stopped ov U_tail
  have hUt1 : 1 ≤ U_tail := le_max_left _ _
  have hMU : M ≤ U_tail := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMlU : M_last ≤ U_tail := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hz : z ∈ nodes (actT b T0 stopped st)
  · let k := blkSteps L (isRegOf L b T0 stopped) z
    obtain ⟨hkL, hreg_lt, hterm⟩ := blkSteps_spec hL (isRegOf L b T0 stopped) z
    have hk_def : k = blkSteps L (isRegOf L b T0 stopped) z := rfl
    rw [← hk_def] at hkL hreg_lt hterm
    obtain ⟨hz_len, hlC_le⟩ := z_length_and_lC_le (σu := σu) (σs := σs) hL hb hMl0 hlC_bdd hbal hroot hz
    rw [← hk_def] at hz_len hlC_le
    rw [z4C_eq_prod_fac hL hz (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hnot_az),
      norm_prod]
    let U : ℕ → ℝ := fun j => if j < k then dpow n ((1 - σ) * (L : ℝ)) else U_tail
    obtain ⟨_, hUprod, _, _⟩ := U_prod_bounds (n := n) (L := L) (k := k) hd hσ hσ1 hUt1
    have hfac : ∀ j ∈ range (k + 1), ‖z4Fac L b T0 stopped st ov σu σs w z k j‖ ≤ U j := by
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
      · rw [z4Fac_eq_blkFac hj_le hreg]
        have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
          rcases hreg with hlt | hrk
          · exact hreg_lt j hlt
          · rcases lt_or_eq_of_le hj_le with hlt | rfl
            · exact hreg_lt j hlt
            · exact hrk
        have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
        have hmem := ball_subset_ball (by linarith : r_eff / 2 ≤ r_eff)
          (hball (z.take (j * L)) hr_reg
            (fun a' pa' h ⟨h1, _⟩ => by cases h; exact hnot_ar h1)
            (fun h => hnot_ar (h ▸ List.prefix_rfl)))
        exact (blkFac_props hM0 hMU hr hblkA hblkC).2.1 _ hmem
      · push Not at hreg
        have hjk : j = k := by omega
        have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
        rw [hjk]
        have h1 : z4Fac L b T0 stopped st ov σu σs w z k k =
            (lC (actT b T0 stopped st) σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ) := by
          dsimp only [z4Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr])]
        rw [h1, show U k = U_tail by simp [U]]
        exact (hlC_le hnr).trans hMlU
    have h1 : ∏ j ∈ range (k + 1), ‖z4Fac L b T0 stopped st ov σu σs w z k j‖ ≤
        U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) := by
      rw [← hUprod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
    have hshift := dpow_shift_le (n := n) hd (α := 1 - σ) (by linarith) (by linarith) hz_len
    have hmono : dpow n ((1 - σ) * (z.length : ℝ)) ≤ dpow n ((1 - ε) * (z.length : ℝ)) :=
      dpow_antitone hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    rw [unionLen_singleton]
    calc _ ≤ U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) := h1
      _ ≤ U_tail * (((n + 1 : ℕ) : ℝ) ^ (Blast L b) * dpow n ((1 - σ) * (z.length : ℝ))) :=
            mul_le_mul_of_nonneg_left hshift (by linarith)
      _ ≤ U_tail * (((n + 1 : ℕ) : ℝ) ^ (Blast L b) * dpow n ((1 - ε) * (z.length : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by positivity)) (by linarith)
      _ = (U_tail * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) * dpow n ((1 - ε) * (z.length : ℝ)) := by ring
  · simp only [z4C, hz, ↓reduceIte, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (dpow_nonneg n _)

/-- Case `(c)` bound (2): `‖z4C ov w z - k3COrig ov z‖ ≤ C₂ ∑_{y∈S} d^{-(1-ε)|[z,y]|}` (`¬ (a <+: z)`). -/
private lemma caseC_bound2 (hd : 2 ≤ n + 1) (hK1r : IfK1OfReal n) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {ε σ r_eff M M_last C_K6 C_abs1 : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hσ1 : σ < 1) (hσε : σ < ε)
    (hr : 0 < r_eff) (hr_le : r_eff ≤ 2) (hM0 : 0 ≤ M) (hMl0 : 0 ≤ M_last) (hCK6 : 0 ≤ C_K6) (hCabs : 0 ≤ C_abs1)
    (habs1 : ∀ m : ℕ, (1 + (m : ℝ)) ^ 1 * dpow n ((1 - σ) * (m : ℝ)) ≤ C_abs1 * dpow n ((1 - ε) * (m : ℝ)))
    (hsand_w : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| < r_eff / 8)
    (hlC_bdd : ∀ s : PTree n, s.mx ≤ Blast L b → ∀ (σs : Pos n → Bool) (γ : Pos n),
      γ ∈ nodes s → |lastC s σs γ| ≤ M_last)
    (hblkA : ∀ (τ : Pos n → Bool) (s : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) (ball (neut n L) r_eff) ∧
      (∀ x ∈ ball (neut n L) r_eff, ‖blkA (𝕜 := ℂ) L (extV x) τ s‖ ≤ dpow n ((1 - σ) * (L : ℝ))) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) x‖ ≤ M)
    (hblkC : ∀ (τ : Pos n → Bool) (γ : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) (ball (neut n L) r_eff) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) x‖ ≤ M)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ} {st σs : Pos n → Bool} {σu : Bool}
    {a z : Pos n} {w : ℂ}
    (hroot : isRegOf L b T0 (stoppedFn L b T0 W θ) [] = true)
    (hov_dvd : L ∣ a.length) (hnot_az : ¬ (a <+: z))
    (hk6_z : |k3C L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) (some (a, pN n)) σu σs z| ≤
      C_K6 * dpow n ((1 - ε) * (z.length : ℝ)))
    (hball : ∀ v : Pos n, isRegOf L b T0 (stoppedFn L b T0 W θ) v = true →
      NotBelowOv (some (a, pN n)) v → v ≠ a →
      (fun s : ShellIx n L => (tf (promAt T0 st) σs (some (a, pN n)) (v ++ s.1) : ℂ)) ∈ ball (neut n L) (r_eff / 2) ∧
      (fun s : ShellIx n L => z4f L b T0 (stoppedFn L b T0 W θ) st (some (a, pN n)) σs w (v ++ s.1)) ∈
        ball (neut n L) (r_eff / 2))
    (hz5_est : ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv (some (a, pN n)) u →
      ‖z4f L b T0 (stoppedFn L b T0 W θ) st (some (a, pN n)) σs w u -
          (tf (promAt T0 st) σs (some (a, pN n)) u : ℂ)‖ ≤
        |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
          ∑ y ∈ (stopSet L b T0 W θ).filter (fun y => u <+: y),
            dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ))) :
    let stopped := stoppedFn L b T0 W θ
    let S := stopSet L b T0 W θ
    let ov := some (a, pN n)
    let U_tail := max 1 (max M M_last)
    let C2 := max (U_tail * ((n + 1 : ℕ) : ℝ) ^ (Blast L b) + C_K6)
      (2 * M * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * C_abs1)
    ‖z4C L b T0 stopped st ov σu σs w z -
        (k3C L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) ov σu σs z : ℂ)‖ ≤
      C2 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := by
  intro stopped S ov U_tail C2
  have hUt1 : 1 ≤ U_tail := le_max_left _ _
  have hMU : M ≤ U_tail := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMlU : M_last ≤ U_tail := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hex : ∃ y ∈ S, y <+: z
  · obtain ⟨y, hyS, hyz⟩ := hex
    have h1 := caseC_bound1 (σu := σu) hd hL hb hε hε1 hσ hσ1 hσε.le hr hM0 hMl0 hlC_bdd hblkA hblkC
      hbal hroot hnot_az (fun v hv hnb hne => (hball v hv hnb hne).2)
    rw [unionLen_singleton] at h1
    have h2 : ‖(k3C L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) ov σu σs z : ℂ)‖ ≤
        C_K6 * dpow n ((1 - ε) * (z.length : ℝ)) := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hk6_z
    have htri := (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hsum : dpow n ((1 - ε) * (z.length : ℝ)) ≤
        ∑ y' ∈ S, dpow n ((1 - ε) * (unionLen [z, y'] : ℝ)) := by
      have heq : unionLen [z, y] = z.length := by
        rw [unionLen_pair_eq_left_of_prefix hyz, unionLen_singleton]
      rw [← heq]
      exact Finset.single_le_sum (f := fun y' => dpow n ((1 - ε) * (unionLen [z, y'] : ℝ)))
        (fun y' _ => dpow_nonneg n _) hyS
    have hC_le : U_tail * ((n + 1 : ℕ) : ℝ) ^ (Blast L b) + C_K6 ≤ C2 := le_max_left _ _
    calc _ ≤ (U_tail * ((n + 1 : ℕ) : ℝ) ^ (Blast L b) + C_K6) * dpow n ((1 - ε) * (z.length : ℝ)) := by
          linarith
      _ ≤ C2 * ∑ y' ∈ S, dpow n ((1 - ε) * (unionLen [z, y'] : ℝ)) :=
          mul_le_mul hC_le hsum (dpow_nonneg n _) (by positivity)
  · push Not at hex
    obtain ⟨hnodes_iff, hsub_eq⟩ := mem_nodes_actT_iff_promAt_of_no_stop hL hb hbal hroot hex
    by_cases hz : z ∈ nodes (actT b T0 stopped st)
    · have hz0 : z ∈ nodes (promAt T0 st) := hnodes_iff.1 hz
      let k := blkSteps L (isRegOf L b T0 stopped) z
      obtain ⟨hkL, hreg_lt, hterm⟩ := blkSteps_spec hL (isRegOf L b T0 stopped) z
      have hk_def : k = blkSteps L (isRegOf L b T0 stopped) z := rfl
      rw [← hk_def] at hkL hreg_lt hterm hsub_eq
      obtain ⟨hz_len, hlC_le⟩ := z_length_and_lC_le (σu := σu) (σs := σs) hL hb hMl0 hlC_bdd hbal hroot hz
      rw [← hk_def] at hz_len hlC_le
      rw [z4C_eq_prod_fac hL hz (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hnot_az),
        k3C_eq_prod_fac hK1r hL hz0 hex (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hnot_az)]
      let U : ℕ → ℝ := fun j => if j < k then dpow n ((1 - σ) * (L : ℝ)) else U_tail
      obtain ⟨hU0, _, hUer1, _⟩ := U_prod_bounds (n := n) (L := L) (k := k) hd hσ hσ1 hUt1
      have hsub_ball : ball (neut n L) (r_eff / 2) ⊆ ball (neut n L) r_eff := ball_subset_ball (by linarith)
      have hlC_eq : isRegOf L b T0 stopped (z.take (k * L)) = false →
          lC (actT b T0 stopped st) σu σs (z.take (k * L)) (z.drop (k * L)) =
            lC (promAt T0 st) σu σs (z.take (k * L)) (z.drop (k * L)) := fun hnr => by
        unfold lC; rw [hsub_eq hnr]
      have hA_le : ∀ j < k + 1, ‖z4Fac L b T0 stopped st ov σu σs w z k j‖ ≤ U j := by
        intro j hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj
        by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
        · rw [z4Fac_eq_blkFac hj_le hreg]
          have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
            rcases hreg with hlt | hrk
            · exact hreg_lt j hlt
            · rcases lt_or_eq_of_le hj_le with hlt | rfl
              · exact hreg_lt j hlt
              · exact hrk
          have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
          exact (blkFac_props hM0 hMU hr hblkA hblkC).2.1 _ (hsub_ball (hball _ hr_reg
            (fun a' pa' h ⟨h1, _⟩ => by cases h; exact hnot_ar h1)
            (fun h => hnot_ar (h ▸ List.prefix_rfl))).2)
        · push Not at hreg
          have hjk : j = k := by omega
          have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
          rw [hjk]
          have h1 : z4Fac L b T0 stopped st ov σu σs w z k k =
              (lC (actT b T0 stopped st) σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ) := by
            dsimp only [z4Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr])]
          rw [h1, show U k = U_tail by simp [U]]; exact (hlC_le hnr).trans hMlU
      have hB_le : ∀ j < k + 1, ‖f0Fac L b T0 stopped st ov σu σs z k j‖ ≤ U j := by
        intro j hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj
        by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
        · rw [f0Fac_eq_blkFac hj_le hreg]
          have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
            rcases hreg with hlt | hrk
            · exact hreg_lt j hlt
            · rcases lt_or_eq_of_le hj_le with hlt | rfl
              · exact hreg_lt j hlt
              · exact hrk
          have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
          exact (blkFac_props hM0 hMU hr hblkA hblkC).2.1 _ (hsub_ball (hball _ hr_reg
            (fun a' pa' h ⟨h1, _⟩ => by cases h; exact hnot_ar h1)
            (fun h => hnot_ar (h ▸ List.prefix_rfl))).1)
        · push Not at hreg
          have hjk : j = k := by omega
          have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
          rw [hjk]
          have h1 : f0Fac L b T0 stopped st ov σu σs z k k =
              (lC (promAt T0 st) σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ) := by
            dsimp only [f0Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr])]
          rw [h1, ← hlC_eq hnr, show U k = U_tail by simp [U]]; exact (hlC_le hnr).trans hMlU
      have htel := prod_sub_prod_bound (k + 1)
        (z4Fac L b T0 stopped st ov σu σs w z k) (f0Fac L b T0 stopped st ov σu σs z k) U hU0 hA_le hB_le
      have hterm_j : ∀ j ∈ range (k + 1),
          (∏ i ∈ (range (k + 1)).erase j, U i) *
            ‖z4Fac L b T0 stopped st ov σu σs w z k j - f0Fac L b T0 stopped st ov σu σs z k j‖ ≤
          (2 * M * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
            ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, y] : ℝ)) := by
        intro j hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
        · rw [z4Fac_eq_blkFac hj_le hreg, f0Fac_eq_blkFac hj_le hreg]
          have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
            rcases hreg with hlt | hrk
            · exact hreg_lt j hlt
            · rcases lt_or_eq_of_le hj_le with hlt | rfl
              · exact hreg_lt j hlt
              · exact hrk
          have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
          have hbp := blkFac_props (σ := σ) (U_tail := U_tail) (z := z) (k := k) (j := j)
            (σu := σu) (σs := σs) hM0 hMU hr hblkA hblkC
          have hb_j := hball (z.take (j * L)) hr_reg
            (fun a' pa' h ⟨h1, _⟩ => by cases h; exact hnot_ar h1)
            (fun h => hnot_ar (h ▸ List.prefix_rfl))
          have hc1 := c1_diff_bound hbp.1 hbp.2.2.1 (hsub_ball hb_j.2) (hsub_ball hb_j.1)
          have hpi_le : ‖(fun s : ShellIx n L => z4f L b T0 stopped st ov σs w (z.take (j * L) ++ s.1)) -
              (fun s : ShellIx n L => (tf (promAt T0 st) σs ov (z.take (j * L) ++ s.1) : ℂ))‖ ≤
              ∑ s : ShellIx n L, ‖z4f L b T0 stopped st ov σs w (z.take (j * L) ++ s.1) -
                (tf (promAt T0 st) σs ov (z.take (j * L) ++ s.1) : ℂ)‖ := by
            rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
            intro s; exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
          have hsh := shell_z5_sum_le hd hL hb hσ hσ1 hr_le hsand_w hbal hov_dvd hr_reg hnot_ar hz5_est
          have hdiff_le : ‖blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st ov σs w (z.take (j * L) ++ s.1)) -
              blkFac L σu σs z k j (fun s : ShellIx n L => (tf (promAt T0 st) σs ov (z.take (j * L) ++ s.1) : ℂ))‖ ≤
              (2 * M) * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y ∧ (z.take (j * L)).length + L ≤ y.length),
                dpow n ((1 - σ) * ((y.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) := by
            calc _ ≤ M * _ := hc1
              _ ≤ M * _ := mul_le_mul_of_nonneg_left hpi_le hM0
              _ ≤ M * (2 * _) := mul_le_mul_of_nonneg_left hsh hM0
              _ = (2 * M) * _ := by ring
          have hsum_shift : dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
              ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y ∧ (z.take (j * L)).length + L ≤ y.length),
                dpow n ((1 - σ) * ((y.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) ≤
              ((n + 1 : ℕ) : ℝ) ^ (L + Blast L b) *
                ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, y] : ℝ)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine (Finset.sum_le_sum fun y hy => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun y _ _ =>
                mul_nonneg (by positivity) (dpow_nonneg n _))
            obtain ⟨_, hry, hylen⟩ := Finset.mem_filter.mp hy
            have hule : unionLen [z, y] ≤ (k * L + (y.length - ((z.take (j * L)).length + L))) + (L + Blast L b) := by
              have h1 := unionLen_pair_le_of_prefix (List.take_prefix (j * L) z) hry
              omega
            rw [← dpow_add, show (1 - σ) * ((k * L : ℕ) : ℝ) +
                (1 - σ) * ((y.length - ((z.take (j * L)).length + L) : ℕ) : ℝ) =
                (1 - σ) * ((k * L + (y.length - ((z.take (j * L)).length + L)) : ℕ) : ℝ) by push_cast; ring]
            exact dpow_shift_le (n := n) hd (α := 1 - σ) (by linarith) (by linarith) hule
          have hpow_eq : ((n + 1 : ℕ) : ℝ) ^ L * ((n + 1 : ℕ) : ℝ) ^ (L + Blast L b) =
              ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) := by
            rw [← pow_add]; congr 1; omega
          calc _ ≤ (((n + 1 : ℕ) : ℝ) ^ L * U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ))) *
                ((2 * M) * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y ∧ (z.take (j * L)).length + L ≤ y.length),
                  dpow n ((1 - σ) * ((y.length - ((z.take (j * L)).length + L) : ℕ) : ℝ))) :=
                mul_le_mul (hUer1 j hj) hdiff_le (norm_nonneg _) (mul_nonneg (by positivity) (dpow_nonneg n _))
            _ = (2 * M * U_tail * ((n + 1 : ℕ) : ℝ) ^ L) *
                (dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
                  ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y ∧ (z.take (j * L)).length + L ≤ y.length),
                    dpow n ((1 - σ) * ((y.length - ((z.take (j * L)).length + L) : ℕ) : ℝ))) := by ring
            _ ≤ (2 * M * U_tail * ((n + 1 : ℕ) : ℝ) ^ L) *
                (((n + 1 : ℕ) : ℝ) ^ (L + Blast L b) *
                  ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, y] : ℝ))) :=
                mul_le_mul_of_nonneg_left hsum_shift (by positivity)
            _ = (2 * M * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
                ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, y] : ℝ)) := by
                rw [← hpow_eq]; ring
        · push Not at hreg
          have hjk : j = k := by omega
          have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
          rw [hjk]
          have heq_fac : z4Fac L b T0 stopped st ov σu σs w z k k =
              f0Fac L b T0 stopped st ov σu σs z k k := by
            dsimp only [z4Fac, f0Fac]
            rw [if_neg (lt_irrefl k), if_neg (by simp [hnr]), if_neg (lt_irrefl k), if_neg (by simp [hnr]),
              hlC_eq hnr]
          rw [heq_fac, sub_self, norm_zero, mul_zero]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
      have hsum_all := htel.trans (Finset.sum_le_sum hterm_j)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_all
      have hC_le : 2 * M * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * C_abs1 ≤ C2 := le_max_right _ _
      have habs_sum : ((k + 1 : ℕ) : ℝ) * ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, y] : ℝ)) ≤
          C_abs1 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have hk_le_u : k ≤ unionLen [z, y] := by
          have h1 : k ≤ k * L := Nat.le_mul_of_pos_right k (by omega)
          have h2 := unionLen_ge_first z [y]; omega
        have hlin : ((k + 1 : ℕ) : ℝ) ≤ (1 + (unionLen [z, y] : ℝ)) ^ 1 := by
          rw [pow_one]; have : (k : ℝ) ≤ (unionLen [z, y] : ℝ) := by exact_mod_cast hk_le_u
          push_cast; linarith
        exact (mul_le_mul_of_nonneg_right hlin (dpow_nonneg n _)).trans (habs1 (unionLen [z, y]))
      calc _ ≤ ((k + 1 : ℕ) : ℝ) * ((2 * M * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
            ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, y] : ℝ))) := hsum_all
        _ = (2 * M * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
            (((k + 1 : ℕ) : ℝ) * ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, y] : ℝ))) := by ring
        _ ≤ (2 * M * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
            (C_abs1 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) :=
            mul_le_mul_of_nonneg_left habs_sum (by positivity)
        _ = (2 * M * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * C_abs1) *
            ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := by ring
        _ ≤ C2 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_le (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
    · have hz0 : z ∉ nodes (promAt T0 st) := fun h => hz (hnodes_iff.2 h)
      simp only [z4C, k3C, hz, hz0, ↓reduceIte, Complex.ofReal_zero, sub_self, norm_zero]
      exact mul_nonneg (le_trans (by positivity) (le_max_right _ _))
        (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)

/-- Case `(c)` bound (3): `‖z4C ov w z - z4C none w z‖ ≤ C₃ d^{-(1-ε)|[a,z]|}` (`¬ (a <+: z)`). -/
private lemma caseC_bound3 (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {ε σ r_eff M M_last C_sw1 C_abs1 : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hσ1 : σ < 1) (hσε : σ < ε)
    (hr : 0 < r_eff) (hM0 : 0 ≤ M) (hMl0 : 0 ≤ M_last) (hCsw1 : 0 ≤ C_sw1) (hCabs : 0 ≤ C_abs1)
    (habs1 : ∀ m : ℕ, (1 + (m : ℝ)) ^ 1 * dpow n ((1 - σ) * (m : ℝ)) ≤ C_abs1 * dpow n ((1 - ε) * (m : ℝ)))
    (hlC_bdd : ∀ s : PTree n, s.mx ≤ Blast L b → ∀ (σs : Pos n → Bool) (γ : Pos n),
      γ ∈ nodes s → |lastC s σs γ| ≤ M_last)
    (hblkA : ∀ (τ : Pos n → Bool) (s : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) (ball (neut n L) r_eff) ∧
      (∀ x ∈ ball (neut n L) r_eff, ‖blkA (𝕜 := ℂ) L (extV x) τ s‖ ≤ dpow n ((1 - σ) * (L : ℝ))) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) x‖ ≤ M)
    (hblkC : ∀ (τ : Pos n → Bool) (γ : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) (ball (neut n L) r_eff) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) x‖ ≤ M)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ} {st σs : Pos n → Bool} {σu : Bool}
    {a z : Pos n} {w : ℂ} {m : ℕ}
    (hroot : isRegOf L b T0 (stoppedFn L b T0 W θ) [] = true)
    (halen : a.length = m * L) (hnot_az : ¬ (a <+: z))
    (hball : ∀ ov' : Option (Pos n × ℝ), (ov' = none ∨ ov' = some (a, pN n)) →
      ∀ v : Pos n, isRegOf L b T0 (stoppedFn L b T0 W θ) v = true →
        NotBelowOv ov' v → (∀ a' pa', ov' = some (a', pa') → v ≠ a') →
        (fun s : ShellIx n L => z4f L b T0 (stoppedFn L b T0 W θ) st ov' σs w (v ++ s.1)) ∈
          ball (neut n L) (r_eff / 2))
    (hsw1 : ∀ j ≤ m,
      ‖z4f L b T0 (stoppedFn L b T0 W θ) st (some (a, pN n)) σs w (a.take (j * L)) -
          z4f L b T0 (stoppedFn L b T0 W θ) st none σs w (a.take (j * L))‖ ≤
        C_sw1 * dpow n ((1 - 3 * σ / 8) * (((m - j) * L : ℕ) : ℝ))) :
    let stopped := stoppedFn L b T0 W θ
    let ov := some (a, pN n)
    let U_tail := max 1 (max M M_last)
    ‖z4C L b T0 stopped st ov σu σs w z - z4C L b T0 stopped st none σu σs w z‖ ≤
      (M * C_sw1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * C_abs1) *
        dpow n ((1 - ε) * (unionLen [a, z] : ℝ)) := by
  intro stopped ov U_tail
  have hUt1 : 1 ≤ U_tail := le_max_left _ _
  have hMU : M ≤ U_tail := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMlU : M_last ≤ U_tail := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hz : z ∈ nodes (actT b T0 stopped st)
  · let k := blkSteps L (isRegOf L b T0 stopped) z
    obtain ⟨hkL, hreg_lt, hterm⟩ := blkSteps_spec hL (isRegOf L b T0 stopped) z
    have hk_def : k = blkSteps L (isRegOf L b T0 stopped) z := rfl
    rw [← hk_def] at hkL hreg_lt hterm
    obtain ⟨hz_len, hlC_le⟩ := z_length_and_lC_le (σu := σu) (σs := σs) hL hb hMl0 hlC_bdd hbal hroot hz
    rw [← hk_def] at hz_len hlC_le
    rw [z4C_eq_prod_fac hL hz (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hnot_az),
      z4C_eq_prod_fac hL hz (ov := none) (fun _ _ h => by cases h)]
    let U : ℕ → ℝ := fun j => if j < k then dpow n ((1 - σ) * (L : ℝ)) else U_tail
    obtain ⟨hU0, _, hUer1, _⟩ := U_prod_bounds (n := n) (L := L) (k := k) hd hσ hσ1 hUt1
    have hsub_ball : ball (neut n L) (r_eff / 2) ⊆ ball (neut n L) r_eff := ball_subset_ball (by linarith)
    have hfac_le : ∀ ov' : Option (Pos n × ℝ), (ov' = none ∨ ov' = ov) →
        ∀ j < k + 1, ‖z4Fac L b T0 stopped st ov' σu σs w z k j‖ ≤ U j := by
      intro ov' hov' j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj
      by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
      · rw [z4Fac_eq_blkFac hj_le hreg]
        have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
          rcases hreg with hlt | hrk
          · exact hreg_lt j hlt
          · rcases lt_or_eq_of_le hj_le with hlt | rfl
            · exact hreg_lt j hlt
            · exact hrk
        have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
        have hnb : NotBelowOv ov' (z.take (j * L)) := fun a' pa' h ⟨h1, _⟩ => by
          rcases hov' with rfl | rfl
          · cases h
          · dsimp only [ov] at h; cases h; exact hnot_ar h1
        have hne : ∀ a' pa', ov' = some (a', pa') → z.take (j * L) ≠ a' := fun a' pa' h heq => by
          rcases hov' with rfl | rfl
          · cases h
          · dsimp only [ov] at h; cases h; exact hnot_ar (heq ▸ List.prefix_rfl)
        exact (blkFac_props hM0 hMU hr hblkA hblkC).2.1 _ (hsub_ball (hball ov' hov' _ hr_reg hnb hne))
      · push Not at hreg
        have hjk : j = k := by omega
        have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
        rw [hjk]
        have h1 : z4Fac L b T0 stopped st ov' σu σs w z k k =
            (lC (actT b T0 stopped st) σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ) := by
          dsimp only [z4Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr])]
        rw [h1, show U k = U_tail by simp [U]]; exact (hlC_le hnr).trans hMlU
    have htel := prod_sub_prod_bound (k + 1)
      (z4Fac L b T0 stopped st ov σu σs w z k) (z4Fac L b T0 stopped st none σu σs w z k) U hU0
      (hfac_le ov (Or.inr rfl)) (hfac_le none (Or.inl rfl))
    have hterm_j : ∀ j ∈ range (k + 1),
        (∏ i ∈ (range (k + 1)).erase j, U i) *
          ‖z4Fac L b T0 stopped st ov σu σs w z k j - z4Fac L b T0 stopped st none σu σs w z k j‖ ≤
        (M * C_sw1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
          dpow n ((1 - σ) * (unionLen [a, z] : ℝ)) := by
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
      · rw [z4Fac_eq_blkFac hj_le hreg, z4Fac_eq_blkFac hj_le hreg]
        have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
          rcases hreg with hlt | hrk
          · exact hreg_lt j hlt
          · rcases lt_or_eq_of_le hj_le with hlt | rfl
            · exact hreg_lt j hlt
            · exact hrk
        have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
        have hbp := blkFac_props (σ := σ) (U_tail := U_tail) (z := z) (k := k) (j := j)
          (σu := σu) (σs := σs) hM0 hMU hr hblkA hblkC
        have hb_ov := hball ov (Or.inr rfl) (z.take (j * L)) hr_reg
          (fun a' pa' h ⟨h1, _⟩ => by dsimp only [ov] at h; cases h; exact hnot_ar h1)
          (fun a' pa' h heq => by dsimp only [ov] at h; cases h; exact hnot_ar (heq ▸ List.prefix_rfl))
        have hb_none := hball none (Or.inl rfl) (z.take (j * L)) hr_reg
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
        have hc1 := c1_diff_bound hbp.1 hbp.2.2.1 (hsub_ball hb_ov) (hsub_ball hb_none)
        have hpi_le : ‖(fun s : ShellIx n L => z4f L b T0 stopped st ov σs w (z.take (j * L) ++ s.1)) -
            (fun s : ShellIx n L => z4f L b T0 stopped st none σs w (z.take (j * L) ++ s.1))‖ ≤
            ∑ s : ShellIx n L, ‖z4f L b T0 stopped st ov σs w (z.take (j * L) ++ s.1) -
              z4f L b T0 stopped st none σs w (z.take (j * L) ++ s.1)‖ := by
          rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
          intro s; exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
        have hsh := shell_sw1_sum_le hd hL hσ hCsw1 halen hr_reg hnot_ar hsw1
        by_cases hra : z.take (j * L) <+: a
        · rw [if_pos hra] at hsh
          have ha_ge : (z.take (j * L)).length + L ≤ a.length := by
            obtain ⟨⟨jr, hjr⟩, _, _, _, _⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl (z.take (j * L))
              .regular ((mem_regRootsT0_iff L b T0 _).1 ((isRegOf_stoppedFn_iff L b T0 W θ _).1 hr_reg).1)
            have hlt : (z.take (j * L)).length < a.length :=
              lt_of_le_of_ne hra.length_le (fun h => hnot_ar (hra.eq_of_length h ▸ List.prefix_rfl))
            rw [hjr, halen] at hlt ⊢
            have hjrm : jr < m := by nlinarith
            nlinarith
          have hule : unionLen [a, z] ≤ (k * L + (a.length - ((z.take (j * L)).length + L))) + (L + Blast L b) := by
            rw [unionLen_pair_comm]
            have h1 := unionLen_pair_le_of_prefix (List.take_prefix (j * L) z) hra
            omega
          have hshift : dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
              dpow n ((1 - σ) * ((a.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) ≤
              ((n + 1 : ℕ) : ℝ) ^ (L + Blast L b) * dpow n ((1 - σ) * (unionLen [a, z] : ℝ)) := by
            rw [← dpow_add, show (1 - σ) * ((k * L : ℕ) : ℝ) +
                (1 - σ) * ((a.length - ((z.take (j * L)).length + L) : ℕ) : ℝ) =
                (1 - σ) * ((k * L + (a.length - ((z.take (j * L)).length + L)) : ℕ) : ℝ) by push_cast; ring]
            exact dpow_shift_le (n := n) hd (α := 1 - σ) (by linarith) (by linarith) hule
          have hpow_eq : ((n + 1 : ℕ) : ℝ) ^ L * ((n + 1 : ℕ) : ℝ) ^ (L + Blast L b) =
              ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) := by rw [← pow_add]; congr 1; omega
          have hdiff_le : ‖blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st ov σs w (z.take (j * L) ++ s.1)) -
              blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st none σs w (z.take (j * L) ++ s.1))‖ ≤
              (M * C_sw1) * dpow n ((1 - σ) * ((a.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) := by
            calc _ ≤ M * _ := hc1
              _ ≤ M * _ := mul_le_mul_of_nonneg_left hpi_le hM0
              _ ≤ M * (C_sw1 * _) := mul_le_mul_of_nonneg_left hsh hM0
              _ = (M * C_sw1) * _ := by ring
          calc _ ≤ (((n + 1 : ℕ) : ℝ) ^ L * U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ))) *
                ((M * C_sw1) * dpow n ((1 - σ) * ((a.length - ((z.take (j * L)).length + L) : ℕ) : ℝ))) :=
                mul_le_mul (hUer1 j hj) hdiff_le (norm_nonneg _) (mul_nonneg (by positivity) (dpow_nonneg n _))
            _ = (M * C_sw1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ L) *
                (dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
                  dpow n ((1 - σ) * ((a.length - ((z.take (j * L)).length + L) : ℕ) : ℝ))) := by ring
            _ ≤ (M * C_sw1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ L) *
                (((n + 1 : ℕ) : ℝ) ^ (L + Blast L b) * dpow n ((1 - σ) * (unionLen [a, z] : ℝ))) :=
                mul_le_mul_of_nonneg_left hshift (by positivity)
            _ = (M * C_sw1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
                dpow n ((1 - σ) * (unionLen [a, z] : ℝ)) := by rw [← hpow_eq]; ring
        · rw [if_neg hra] at hsh
          have h0 : ‖blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st ov σs w (z.take (j * L) ++ s.1)) -
              blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st none σs w (z.take (j * L) ++ s.1))‖ ≤ 0 :=
            hc1.trans ((mul_le_mul_of_nonneg_left (hpi_le.trans hsh) hM0).trans (by simp))
          have h0eq : ‖blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st ov σs w (z.take (j * L) ++ s.1)) -
              blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st none σs w (z.take (j * L) ++ s.1))‖ = 0 :=
            le_antisymm h0 (norm_nonneg _)
          rw [h0eq, mul_zero]; exact mul_nonneg (by positivity) (dpow_nonneg n _)
      · push Not at hreg
        have hjk : j = k := by omega
        have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
        rw [hjk]
        have heq_fac : z4Fac L b T0 stopped st ov σu σs w z k k =
            z4Fac L b T0 stopped st none σu σs w z k k := by
          dsimp only [z4Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr]), if_neg (lt_irrefl k), if_neg (by simp [hnr])]
        rw [heq_fac, sub_self, norm_zero, mul_zero]
        exact mul_nonneg (by positivity) (dpow_nonneg n _)
    have hsum_all := htel.trans (Finset.sum_le_sum hterm_j)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_all
    have hk_le_u : k ≤ unionLen [a, z] := by
      have h1 : k ≤ k * L := Nat.le_mul_of_pos_right k (by omega)
      have h2 := unionLen_ge_second a z []; omega
    have hlin : ((k + 1 : ℕ) : ℝ) ≤ (1 + (unionLen [a, z] : ℝ)) ^ 1 := by
      rw [pow_one]; have : (k : ℝ) ≤ (unionLen [a, z] : ℝ) := by exact_mod_cast hk_le_u
      push_cast; linarith
    calc _ ≤ ((k + 1 : ℕ) : ℝ) * ((M * C_sw1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
          dpow n ((1 - σ) * (unionLen [a, z] : ℝ))) := hsum_all
      _ = (M * C_sw1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
          (((k + 1 : ℕ) : ℝ) * dpow n ((1 - σ) * (unionLen [a, z] : ℝ))) := by ring
      _ ≤ (M * C_sw1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
          ((1 + (unionLen [a, z] : ℝ)) ^ 1 * dpow n ((1 - σ) * (unionLen [a, z] : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlin (dpow_nonneg n _)) (by positivity)
      _ ≤ (M * C_sw1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
          (C_abs1 * dpow n ((1 - ε) * (unionLen [a, z] : ℝ))) :=
          mul_le_mul_of_nonneg_left (habs1 (unionLen [a, z])) (by positivity)
      _ = (M * C_sw1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * C_abs1) *
          dpow n ((1 - ε) * (unionLen [a, z] : ℝ)) := by ring
  · simp only [z4C, hz, ↓reduceIte, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (dpow_nonneg n _)

/-- Case `(c)` bound (4): `‖∇_q (z4C ov w z)‖ ≤ C₄ d^{-(1-ε)|[z,q]|}` (`¬ (a <+: z)`). -/
private lemma caseC_bound4 (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {ε σ r_eff M M_last C_z7 C_abs1 : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hσ1 : σ < 1) (hσε : σ < ε)
    (hr : 0 < r_eff) (hr_le : r_eff ≤ 2) (hM0 : 0 ≤ M) (hMl0 : 0 ≤ M_last) (hCz7 : 0 ≤ C_z7) (hCabs : 0 ≤ C_abs1)
    (habs1 : ∀ m : ℕ, (1 + (m : ℝ)) ^ 1 * dpow n ((1 - σ) * (m : ℝ)) ≤ C_abs1 * dpow n ((1 - ε) * (m : ℝ)))
    (hlC_bdd : ∀ s : PTree n, s.mx ≤ Blast L b → ∀ (σs : Pos n → Bool) (γ : Pos n),
      γ ∈ nodes s → |lastC s σs γ| ≤ M_last)
    (hblkA : ∀ (τ : Pos n → Bool) (s : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) (ball (neut n L) r_eff) ∧
      (∀ x ∈ ball (neut n L) r_eff, ‖blkA (𝕜 := ℂ) L (extV x) τ s‖ ≤ dpow n ((1 - σ) * (L : ℝ))) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) x‖ ≤ M)
    (hblkC : ∀ (τ : Pos n → Bool) (γ : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) (ball (neut n L) r_eff) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) x‖ ≤ M)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ} {st σs : Pos n → Bool} {σu : Bool}
    {a q z : Pos n} {w : ℂ}
    (hq_leaf : q ∈ leaves (shortAt b T0 (stoppedFn L b T0 W θ)))
    (hroot : isRegOf L b T0 (stoppedFn L b T0 W θ) [] = true)
    (hov_dvd : L ∣ a.length) (hnot_az : ¬ (a <+: z))
    (hball : ∀ st' : Pos n → Bool, ∀ v : Pos n, isRegOf L b T0 (stoppedFn L b T0 W θ) v = true →
      NotBelowOv (some (a, pN n)) v → v ≠ a →
      (fun s : ShellIx n L => (tf (promAt T0 st') σs (some (a, pN n)) (v ++ s.1) : ℂ)) ∈ ball (neut n L) (r_eff / 2) ∧
      (fun s : ShellIx n L => z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w (v ++ s.1)) ∈
        ball (neut n L) (r_eff / 2))
    (hZ7 : ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv (some (a, pN n)) u → u <+: q →
      ‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w u) st q‖ +
        ‖nablaQ (fun st' => (tf (promAt T0 st') σs (some (a, pN n)) u : ℂ)) st q‖ ≤
          C_z7 * dpow n ((1 - σ) * (unionLenFrom u [q] : ℝ))) :
    let stopped := stoppedFn L b T0 W θ
    let ov := some (a, pN n)
    let U_tail := max 1 (max M M_last)
    let C_q1 := max C_z7 (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b))
    let C4 := max (2 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * Blast L b))
      (M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * C_abs1)
    ‖nablaQ (fun st' => z4C L b T0 stopped st' ov σu σs w z) st q‖ ≤
      C4 * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := by
  intro stopped ov U_tail C_q1 C4
  have hUt1 : 1 ≤ U_tail := le_max_left _ _
  have hMU : M ≤ U_tail := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMlU : M_last ≤ U_tail := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCq1_0 : 0 ≤ C_q1 := le_trans hCz7 (le_max_left _ _)
  let k := blkSteps L (isRegOf L b T0 stopped) z
  obtain ⟨hkL, hreg_lt, hterm⟩ := blkSteps_spec hL (isRegOf L b T0 stopped) z
  have hk_def : k = blkSteps L (isRegOf L b T0 stopped) z := rfl
  rw [← hk_def] at hkL hreg_lt hterm
  let st₁ := Function.update st q true
  let st₀ := Function.update st q false
  by_cases hlastq : isRegOf L b T0 stopped (z.take (k * L)) = false ∧ z.take (k * L) <+: q
  · obtain ⟨hnr_k, hrkq⟩ := hlastq
    have hk1 : 1 ≤ k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.zero_mul, List.take_zero, hroot] at hnr_k; cases hnr_k
    obtain ⟨⟨su, hsu, hmx⟩, _⟩ := last_piece_sub_le_Blast hL hb hbal hk1 hkL (hreg_lt (k - 1) (by omega)) hnr_k
    have hq_eq : z.take (k * L) ++ q.drop (z.take (k * L)).length = q := by obtain ⟨t, rfl⟩ := hrkq; simp
    have hq_len_le : q.length - (z.take (k * L)).length ≤ Blast L b := by
      have := length_le_mx_of_mem_leaves ((mem_leaves_of_sub hsu).1 (by rwa [hq_eq]))
      rw [List.length_drop] at this; omega
    have hule : unionLen [z, q] ≤ unionLen [z] + Blast L b := by
      have h1 := unionLen_pair_le_of_prefix (List.take_prefix (k * L) z) hrkq
      rw [unionLen_singleton]; omega
    have hb1 := caseC_bound1 (σu := σu) hd hL hb hε hε1 hσ hσ1 hσε.le hr hM0 hMl0 hlC_bdd hblkA hblkC
      hbal hroot hnot_az (fun v hv hnb hne => (hball st₁ v hv hnb hne).2)
    have hb0 := caseC_bound1 (σu := σu) hd hL hb hε hε1 hσ hσ1 hσε.le hr hM0 hMl0 hlC_bdd hblkA hblkC
      hbal hroot hnot_az (fun v hv hnb hne => (hball st₀ v hv hnb hne).2)
    have hshift := dpow_shift_le (n := n) hd (α := 1 - ε) (by linarith) (by linarith) hule
    have hpow_eq : ((n + 1 : ℕ) : ℝ) ^ (Blast L b) * ((n + 1 : ℕ) : ℝ) ^ (Blast L b) =
        ((n + 1 : ℕ) : ℝ) ^ (2 * Blast L b) := by rw [← pow_add, two_mul]
    have hC_le : 2 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * Blast L b) ≤ C4 := le_max_left _ _
    calc ‖nablaQ (fun st' => z4C L b T0 stopped st' ov σu σs w z) st q‖
        ≤ ‖z4C L b T0 stopped st₁ ov σu σs w z‖ + ‖z4C L b T0 stopped st₀ ov σu σs w z‖ := norm_sub_le _ _
      _ ≤ 2 * (U_tail * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) * dpow n ((1 - ε) * (unionLen [z] : ℝ)) := by linarith
      _ ≤ 2 * (U_tail * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) *
            (((n + 1 : ℕ) : ℝ) ^ (Blast L b) * dpow n ((1 - ε) * (unionLen [z, q] : ℝ))) :=
            mul_le_mul_of_nonneg_left hshift (by positivity)
      _ = (2 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * Blast L b)) * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := by
            rw [← hpow_eq]; ring
      _ ≤ C4 * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := mul_le_mul_of_nonneg_right hC_le (dpow_nonneg n _)
  · have hnotq : isRegOf L b T0 stopped (z.take (k * L)) = false → ¬ (z.take (k * L) <+: q) :=
      fun h1 h2 => hlastq ⟨h1, h2⟩
    obtain ⟨hnodes_iff, hsub_eq⟩ := mem_nodes_actT_update_iff (st := st) hL hb hroot hnotq
    rw [← hk_def] at hsub_eq
    by_cases hz : z ∈ nodes (actT b T0 stopped st₁)
    · have hz0 : z ∈ nodes (actT b T0 stopped st₀) := hnodes_iff.1 hz
      obtain ⟨hz_len, hlC_le1⟩ := z_length_and_lC_le (σu := σu) (σs := σs) hL hb hMl0 hlC_bdd hbal hroot hz
      obtain ⟨_, hlC_le0⟩ := z_length_and_lC_le (σu := σu) (σs := σs) hL hb hMl0 hlC_bdd hbal hroot hz0
      rw [← hk_def] at hz_len hlC_le1 hlC_le0
      have hlC_eq : isRegOf L b T0 stopped (z.take (k * L)) = false →
          lC (actT b T0 stopped st₁) σu σs (z.take (k * L)) (z.drop (k * L)) =
            lC (actT b T0 stopped st₀) σu σs (z.take (k * L)) (z.drop (k * L)) := fun hnr => by
        unfold lC; rw [hsub_eq hnr]
      dsimp only [nablaQ]
      rw [z4C_eq_prod_fac hL hz (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hnot_az),
        z4C_eq_prod_fac hL hz0 (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hnot_az)]
      let U : ℕ → ℝ := fun j => if j < k then dpow n ((1 - σ) * (L : ℝ)) else U_tail
      obtain ⟨hU0, _, hUer1, _⟩ := U_prod_bounds (n := n) (L := L) (k := k) hd hσ hσ1 hUt1
      have hsub_ball : ball (neut n L) (r_eff / 2) ⊆ ball (neut n L) r_eff := ball_subset_ball (by linarith)
      have hfac_le : ∀ st' : Pos n → Bool,
          (isRegOf L b T0 stopped (z.take (k * L)) = false →
            ‖(lC (actT b T0 stopped st') σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ)‖ ≤ M_last) →
          ∀ j < k + 1, ‖z4Fac L b T0 stopped st' ov σu σs w z k j‖ ≤ U j := by
        intro st' hlC' j hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj
        by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
        · rw [z4Fac_eq_blkFac hj_le hreg]
          have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
            rcases hreg with hlt | hrk
            · exact hreg_lt j hlt
            · rcases lt_or_eq_of_le hj_le with hlt | rfl
              · exact hreg_lt j hlt
              · exact hrk
          have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
          exact (blkFac_props hM0 hMU hr hblkA hblkC).2.1 _ (hsub_ball (hball st' _ hr_reg
            (fun a' pa' h ⟨h1, _⟩ => by cases h; exact hnot_ar h1)
            (fun h => hnot_ar (h ▸ List.prefix_rfl))).2)
        · push Not at hreg
          have hjk : j = k := by omega
          have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
          rw [hjk]
          have h1 : z4Fac L b T0 stopped st' ov σu σs w z k k =
              (lC (actT b T0 stopped st') σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ) := by
            dsimp only [z4Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr])]
          rw [h1, show U k = U_tail by simp [U]]; exact (hlC' hnr).trans hMlU
      have htel := prod_sub_prod_bound (k + 1)
        (z4Fac L b T0 stopped st₁ ov σu σs w z k) (z4Fac L b T0 stopped st₀ ov σu σs w z k) U hU0
        (hfac_le st₁ hlC_le1) (hfac_le st₀ hlC_le0)
      have hterm_j : ∀ j ∈ range (k + 1),
          (∏ i ∈ (range (k + 1)).erase j, U i) *
            ‖z4Fac L b T0 stopped st₁ ov σu σs w z k j - z4Fac L b T0 stopped st₀ ov σu σs w z k j‖ ≤
          (M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
            dpow n ((1 - σ) * (unionLen [z, q] : ℝ)) := by
        intro j hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
        · rw [z4Fac_eq_blkFac hj_le hreg, z4Fac_eq_blkFac hj_le hreg]
          have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
            rcases hreg with hlt | hrk
            · exact hreg_lt j hlt
            · rcases lt_or_eq_of_le hj_le with hlt | rfl
              · exact hreg_lt j hlt
              · exact hrk
          have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
          have hr_nb : NotBelowOv ov (z.take (j * L)) := fun a' pa' h ⟨h1, _⟩ => by
            dsimp only [ov] at h; cases h; exact hnot_ar h1
          have hr_ne : ∀ a' pa', ov = some (a', pa') → z.take (j * L) ≠ a' := fun a' pa' h heq => by
            dsimp only [ov] at h; cases h; exact hnot_ar (heq ▸ List.prefix_rfl)
          have hbp := blkFac_props (σ := σ) (U_tail := U_tail) (z := z) (k := k) (j := j)
            (σu := σu) (σs := σs) hM0 hMU hr hblkA hblkC
          have hc1 := c1_diff_bound hbp.1 hbp.2.2.1
            (hsub_ball (hball st₁ _ hr_reg hr_nb (hr_ne a (pN n) rfl)).2)
            (hsub_ball (hball st₀ _ hr_reg hr_nb (hr_ne a (pN n) rfl)).2)
          have hpi_le : ‖(fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) -
              (fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1))‖ ≤
              ∑ s : ShellIx n L, ‖z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1) -
                z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1)‖ := by
            rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
            intro s; exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
          have hsh := (shell_q_sum_le hd hL hb hσ hσ1 hr hr_le hCz7 hbal hq_leaf hr_reg hr_nb hr_ne
            (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hov_dvd)
            (fun st' => hball st' _ hr_reg hr_nb (hr_ne a (pN n) rfl)) hZ7).1
          by_cases hrq : z.take (j * L) <+: q
          · rw [if_pos hrq] at hsh
            obtain ⟨_, sv', hsv', hmn'⟩ := shortAt_prefix_mn_of_isReg hL hb hr_reg
            have hq_ge : (z.take (j * L)).length + L ≤ q.length := by
              have hq_eq : z.take (j * L) ++ q.drop (z.take (j * L)).length = q := by obtain ⟨t, rfl⟩ := hrq; simp
              have h1 := mn_le_length_of_mem_leaves sv' _ ((mem_leaves_of_sub hsv').1 (by rwa [hq_eq]))
              rw [List.length_drop] at h1; have := hrq.length_le; omega
            have hule : unionLen [z, q] ≤
                (k * L + (q.length - ((z.take (j * L)).length + L))) + (L + Blast L b) := by
              have h1 := unionLen_pair_le_of_prefix (List.take_prefix (j * L) z) hrq
              omega
            have hshift : dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
                dpow n ((1 - σ) * ((q.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) ≤
                ((n + 1 : ℕ) : ℝ) ^ (L + Blast L b) * dpow n ((1 - σ) * (unionLen [z, q] : ℝ)) := by
              rw [← dpow_add, show (1 - σ) * ((k * L : ℕ) : ℝ) +
                  (1 - σ) * ((q.length - ((z.take (j * L)).length + L) : ℕ) : ℝ) =
                  (1 - σ) * ((k * L + (q.length - ((z.take (j * L)).length + L)) : ℕ) : ℝ) by push_cast; ring]
              exact dpow_shift_le (n := n) hd (α := 1 - σ) (by linarith) (by linarith) hule
            have hpow_eq : ((n + 1 : ℕ) : ℝ) ^ L * ((n + 1 : ℕ) : ℝ) ^ (L + Blast L b) =
                ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) := by rw [← pow_add]; congr 1; omega
            have hdiff_le : ‖blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) -
                blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1))‖ ≤
                (M * C_q1) * dpow n ((1 - σ) * ((q.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) := by
              calc _ ≤ M * _ := hc1
                _ ≤ M * _ := mul_le_mul_of_nonneg_left hpi_le hM0
                _ ≤ M * (C_q1 * _) := mul_le_mul_of_nonneg_left hsh hM0
                _ = (M * C_q1) * _ := by ring
            calc _ ≤ (((n + 1 : ℕ) : ℝ) ^ L * U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ))) *
                  ((M * C_q1) * dpow n ((1 - σ) * ((q.length - ((z.take (j * L)).length + L) : ℕ) : ℝ))) :=
                  mul_le_mul (hUer1 j hj) hdiff_le (norm_nonneg _) (mul_nonneg (by positivity) (dpow_nonneg n _))
              _ = (M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ L) *
                  (dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
                    dpow n ((1 - σ) * ((q.length - ((z.take (j * L)).length + L) : ℕ) : ℝ))) := by ring
              _ ≤ (M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ L) *
                  (((n + 1 : ℕ) : ℝ) ^ (L + Blast L b) * dpow n ((1 - σ) * (unionLen [z, q] : ℝ))) :=
                  mul_le_mul_of_nonneg_left hshift (by positivity)
              _ = (M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
                  dpow n ((1 - σ) * (unionLen [z, q] : ℝ)) := by rw [← hpow_eq]; ring
          · rw [if_neg hrq] at hsh
            have h0eq : ‖blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) -
                blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1))‖ = 0 :=
              le_antisymm (hc1.trans ((mul_le_mul_of_nonneg_left (hpi_le.trans hsh) hM0).trans (by simp))) (norm_nonneg _)
            rw [h0eq, mul_zero]; exact mul_nonneg (by positivity) (dpow_nonneg n _)
        · push Not at hreg
          have hjk : j = k := by omega
          have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
          rw [hjk]
          have heq_fac : z4Fac L b T0 stopped st₁ ov σu σs w z k k =
              z4Fac L b T0 stopped st₀ ov σu σs w z k k := by
            dsimp only [z4Fac]
            rw [if_neg (lt_irrefl k), if_neg (by simp [hnr]), if_neg (lt_irrefl k), if_neg (by simp [hnr]),
              hlC_eq hnr]
          rw [heq_fac, sub_self, norm_zero, mul_zero]
          exact mul_nonneg (by positivity) (dpow_nonneg n _)
      have hsum_all := htel.trans (Finset.sum_le_sum hterm_j)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_all
      have hk_le_u : k ≤ unionLen [z, q] := by
        have h1 : k ≤ k * L := Nat.le_mul_of_pos_right k (by omega)
        have h2 := unionLen_ge_first z [q]; omega
      have hlin : ((k + 1 : ℕ) : ℝ) ≤ (1 + (unionLen [z, q] : ℝ)) ^ 1 := by
        rw [pow_one]; have : (k : ℝ) ≤ (unionLen [z, q] : ℝ) := by exact_mod_cast hk_le_u
        push_cast; linarith
      have hC_le : M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * C_abs1 ≤ C4 := le_max_right _ _
      calc _ ≤ ((k + 1 : ℕ) : ℝ) * ((M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
            dpow n ((1 - σ) * (unionLen [z, q] : ℝ))) := hsum_all
        _ = (M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
            (((k + 1 : ℕ) : ℝ) * dpow n ((1 - σ) * (unionLen [z, q] : ℝ))) := by ring
        _ ≤ (M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
            ((1 + (unionLen [z, q] : ℝ)) ^ 1 * dpow n ((1 - σ) * (unionLen [z, q] : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlin (dpow_nonneg n _)) (by positivity)
        _ ≤ (M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b)) *
            (C_abs1 * dpow n ((1 - ε) * (unionLen [z, q] : ℝ))) :=
            mul_le_mul_of_nonneg_left (habs1 (unionLen [z, q])) (by positivity)
        _ = (M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * C_abs1) *
            dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := by ring
        _ ≤ C4 * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := mul_le_mul_of_nonneg_right hC_le (dpow_nonneg n _)
    · have hz0 : z ∉ nodes (actT b T0 stopped st₀) := fun h => hz (hnodes_iff.2 h)
      change ‖z4C L b T0 stopped st₁ ov σu σs w z - z4C L b T0 stopped st₀ ov σu σs w z‖ ≤ _
      simp only [z4C, hz, hz0, ↓reduceIte, sub_self, norm_zero]
      exact mul_nonneg (le_trans (by positivity) (le_max_left _ _)) (dpow_nonneg n _)

/-- Single-factor mixed difference bound for `caseC_bound5`. -/
private lemma caseC_bound5_single (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {σ r_eff M M_last C_z7 : ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) (hr : 0 < r_eff) (hr_le : r_eff ≤ 2)
    (hM0 : 0 ≤ M) (hCz7 : 0 ≤ C_z7)
    (hsand_w : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| < r_eff / 8)
    (hblkA : ∀ (τ : Pos n → Bool) (s : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) (ball (neut n L) r_eff) ∧
      (∀ x ∈ ball (neut n L) r_eff, ‖blkA (𝕜 := ℂ) L (extV x) τ s‖ ≤ dpow n ((1 - σ) * (L : ℝ))) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) x‖ ≤ M)
    (hblkC : ∀ (τ : Pos n → Bool) (γ : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) (ball (neut n L) r_eff) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) x‖ ≤ M)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ} {st σs : Pos n → Bool} {σu : Bool}
    {a q z : Pos n} {w : ℂ} {k j : ℕ}
    (hq_leaf : q ∈ leaves (shortAt b T0 (stoppedFn L b T0 W θ)))
    (hov_dvd : L ∣ a.length) (hnot_az : ¬ (a <+: z))
    (hreg_lt : ∀ i < k, isRegOf L b T0 (stoppedFn L b T0 W θ) (z.take (i * L)) = true)
    (hz_len : z.length ≤ k * L + Blast L b)
    (hball : ∀ st' : Pos n → Bool, ∀ v : Pos n, isRegOf L b T0 (stoppedFn L b T0 W θ) v = true →
      NotBelowOv (some (a, pN n)) v → v ≠ a →
      (fun s : ShellIx n L => (tf (promAt T0 st') σs (some (a, pN n)) (v ++ s.1) : ℂ)) ∈ ball (neut n L) (r_eff / 2) ∧
      (fun s : ShellIx n L => z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w (v ++ s.1)) ∈
        ball (neut n L) (r_eff / 2))
    (hz5_est : ∀ st' : Pos n → Bool, ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u →
      NotBelowOv (some (a, pN n)) u →
      ‖z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w u -
          (tf (promAt T0 st') σs (some (a, pN n)) u : ℂ)‖ ≤
        |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
          ∑ y ∈ (stopSet L b T0 W θ).filter (fun y => u <+: y),
            dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)))
    (hZ7 : ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv (some (a, pN n)) u → u <+: q →
      (‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w u) st q‖ +
        ‖nablaQ (fun st' => (tf (promAt T0 st') σs (some (a, pN n)) u : ℂ)) st q‖ ≤
          C_z7 * dpow n ((1 - σ) * (unionLenFrom u [q] : ℝ))) ∧
      (‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w u -
          (tf (promAt T0 st') σs (some (a, pN n)) u : ℂ)) st q‖ ≤
        C_z7 * ∑ y ∈ (stopSet L b T0 W θ).filter (fun y => u <+: y),
          dpow n ((1 - σ) * (unionLenFrom u [q, y] : ℝ))))
    (hlC_all_eq : isRegOf L b T0 (stoppedFn L b T0 W θ) (z.take (k * L)) = false →
      z4Fac L b T0 (stoppedFn L b T0 W θ) (Function.update st q true) (some (a, pN n)) σu σs w z k k =
        z4Fac L b T0 (stoppedFn L b T0 W θ) (Function.update st q false) (some (a, pN n)) σu σs w z k k ∧
      z4Fac L b T0 (stoppedFn L b T0 W θ) (Function.update st q true) (some (a, pN n)) σu σs w z k k =
        f0Fac L b T0 (stoppedFn L b T0 W θ) (Function.update st q true) (some (a, pN n)) σu σs z k k ∧
      z4Fac L b T0 (stoppedFn L b T0 W θ) (Function.update st q true) (some (a, pN n)) σu σs w z k k =
        f0Fac L b T0 (stoppedFn L b T0 W θ) (Function.update st q false) (some (a, pN n)) σu σs z k k)
    (hj : j ∈ range (k + 1)) :
    let stopped := stoppedFn L b T0 W θ
    let S := stopSet L b T0 W θ
    let ov := some (a, pN n)
    let U_tail := max 1 (max M M_last)
    let C_q1 := max C_z7 (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b))
    let U : ℕ → ℝ := fun i => if i < k then dpow n ((1 - σ) * (L : ℝ)) else U_tail
    let st₁ := Function.update st q true
    let st₀ := Function.update st q false
    (∏ i ∈ (range (k + 1)).erase j, U i) *
      ‖(z4Fac L b T0 stopped st₁ ov σu σs w z k j - f0Fac L b T0 stopped st₁ ov σu σs z k j) -
       (z4Fac L b T0 stopped st₀ ov σu σs w z k j - f0Fac L b T0 stopped st₀ ov σu σs z k j)‖ ≤
      ((M * C_z7 + 4 * M * C_q1) * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
        ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ)) := by
  intro stopped S ov U_tail C_q1 U st₁ st₀
  have hUt1 : 1 ≤ U_tail := le_max_left _ _
  have hMU : M ≤ U_tail := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCq1_0 : 0 ≤ C_q1 := le_trans hCz7 (le_max_left _ _)
  obtain ⟨_, _, hUer1, _⟩ := U_prod_bounds (n := n) (L := L) (k := k) hd hσ hσ1 hUt1
  have hsub_ball : ball (neut n L) (r_eff / 2) ⊆ ball (neut n L) r_eff := ball_subset_ball (by linarith)
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
  · have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
      rcases hreg with hlt | hrk
      · exact hreg_lt j hlt
      · rcases lt_or_eq_of_le hj_le with hlt | rfl
        · exact hreg_lt j hlt
        · exact hrk
    have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
    have hr_nb : NotBelowOv ov (z.take (j * L)) := fun a' pa' h ⟨h1, _⟩ => by
      dsimp only [ov] at h; cases h; exact hnot_ar h1
    have hr_ne : ∀ a' pa', ov = some (a', pa') → z.take (j * L) ≠ a' := fun a' pa' h heq => by
      dsimp only [ov] at h; cases h; exact hnot_ar (heq ▸ List.prefix_rfl)
    have hbp := blkFac_props (σ := σ) (U_tail := U_tail) (z := z) (k := k) (j := j)
      (σu := σu) (σs := σs) hM0 hMU hr hblkA hblkC
    have hb1 := hball st₁ _ hr_reg hr_nb (hr_ne a (pN n) rfl)
    have hb0 := hball st₀ _ hr_reg hr_nb (hr_ne a (pN n) rfl)
    have hmix := blk_mixed_diff_bound hM0 hbp.1 hbp.2.2.1 hbp.2.2.2
      (hsub_ball hb1.2) (hsub_ball hb0.2) (hsub_ball hb1.1) (hsub_ball hb0.1)
    have hABCD_eq :
        (z4Fac L b T0 stopped st₁ ov σu σs w z k j - f0Fac L b T0 stopped st₁ ov σu σs z k j) -
        (z4Fac L b T0 stopped st₀ ov σu σs w z k j - f0Fac L b T0 stopped st₀ ov σu σs z k j) =
        (blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) -
         blkFac L σu σs z k j (fun s : ShellIx n L => (tf (promAt T0 st₁) σs ov (z.take (j * L) ++ s.1) : ℂ))) -
        (blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1)) -
         blkFac L σu σs z k j (fun s : ShellIx n L => (tf (promAt T0 st₀) σs ov (z.take (j * L) ++ s.1) : ℂ))) := by
      rw [z4Fac_eq_blkFac hj_le hreg, f0Fac_eq_blkFac hj_le hreg,
        z4Fac_eq_blkFac hj_le hreg, f0Fac_eq_blkFac hj_le hreg]
    rw [hABCD_eq]
    by_cases hrq : z.take (j * L) <+: q
    · obtain ⟨_, sv', hsv', hmn'⟩ := shortAt_prefix_mn_of_isReg hL hb hr_reg
      have hq_ge : (z.take (j * L)).length + L ≤ q.length := by
        have hq_eq : z.take (j * L) ++ q.drop (z.take (j * L)).length = q := by obtain ⟨t, rfl⟩ := hrq; simp
        have h1 := mn_le_length_of_mem_leaves sv' _ ((mem_leaves_of_sub hsv').1 (by rwa [hq_eq]))
        rw [List.length_drop] at h1; have := hrq.length_le; omega
      have hsh_m := shell_mixed_z5_sum_le hL hb hCz7 hbal hq_leaf hov_dvd hr_reg hnot_ar
        (fun u hu hru hnb huq => (hZ7 u hu hru hnb huq).2)
      dsimp only at hsh_m
      rw [if_pos hrq] at hsh_m
      have hsh_z1 := shell_z5_sum_le hd hL hb hσ hσ1 hr_le hsand_w hbal hov_dvd hr_reg hnot_ar (hz5_est st₁)
      have hsh_z0 := shell_z5_sum_le hd hL hb hσ hσ1 hr_le hsand_w hbal hov_dvd hr_reg hnot_ar (hz5_est st₀)
      have hsh_q := (shell_q_sum_le hd hL hb hσ hσ1 hr hr_le hCz7 hbal hq_leaf hr_reg hr_nb hr_ne
        (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hov_dvd)
        (fun st' => hball st' _ hr_reg hr_nb (hr_ne a (pN n) rfl))
        (fun u hu hru hnb huq => (hZ7 u hu hru hnb huq).1)).2
      rw [if_pos hrq] at hsh_q
      have hpi_le : ∀ f : ShellIx n L → ℂ, ‖f‖ ≤ ∑ s : ShellIx n L, ‖f s‖ := fun f => by
        rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
        intro s; exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
      have hsub1 : dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
          (M * ∑ s : ShellIx n L,
            ‖(z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1) -
              (tf (promAt T0 st₁) σs ov (z.take (j * L) ++ s.1) : ℂ)) -
             (z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1) -
              (tf (promAt T0 st₀) σs ov (z.take (j * L) ++ s.1) : ℂ))‖) ≤
          (M * C_z7 * ((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b)) *
            ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ)) := by
        have hsum_sh : dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
            ∑ y ∈ S.filter (fun y => q.take ((z.take (j * L)).length + L) <+: y),
              dpow n ((1 - σ) * (unionLenFrom (q.take ((z.take (j * L)).length + L)) [q, y] : ℝ)) ≤
            ((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b) *
              ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine (Finset.sum_le_sum fun y hy => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun _ _ _ =>
              mul_nonneg (by positivity) (dpow_nonneg n _))
          have huy : q.take ((z.take (j * L)).length + L) <+: y := (Finset.mem_filter.mp hy).2
          have hru : z.take (j * L) <+: q.take ((z.take (j * L)).length + L) := by
            conv_lhs =>
              rw [← prefix_take_eq hrq, ← min_eq_left (Nat.le_add_right (z.take (j * L)).length L),
                ← List.take_take]
            exact List.take_prefix _ _
          have hule : unionLen [z, q, y] ≤
              (k * L + unionLenFrom (q.take ((z.take (j * L)).length + L)) [q, y]) + (3 * L + Blast L b) := by
            have h1 := unionLen_triple_le_of_unionLenFrom hru (List.take_prefix (j * L) z)
              (List.take_prefix _ q) huy
            have hlen_u : (q.take ((z.take (j * L)).length + L)).length = (z.take (j * L)).length + L := by
              rw [List.length_take, min_eq_left hq_ge]
            omega
          rw [← dpow_add, show (1 - σ) * ((k * L : ℕ) : ℝ) +
              (1 - σ) * (unionLenFrom (q.take ((z.take (j * L)).length + L)) [q, y] : ℝ) =
              (1 - σ) * ((k * L + unionLenFrom (q.take ((z.take (j * L)).length + L)) [q, y] : ℕ) : ℝ) by
                push_cast; ring]
          exact dpow_shift_le (n := n) hd (α := 1 - σ) (by linarith) (by linarith) hule
        calc dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (M * _)
            ≤ dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (M * (C_z7 * _)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsh_m hM0) (dpow_nonneg n _)
          _ = (M * C_z7) * (dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * _) := by ring
          _ ≤ (M * C_z7) * (((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b) * _) :=
                mul_le_mul_of_nonneg_left hsum_sh (by positivity)
          _ = _ := by ring
      have hsub2 : dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
          (M *
            (‖(fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1)) -
              (fun s : ShellIx n L => (tf (promAt T0 st₀) σs ov (z.take (j * L) ++ s.1) : ℂ))‖ +
             ‖(fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) -
              (fun s : ShellIx n L => (tf (promAt T0 st₁) σs ov (z.take (j * L) ++ s.1) : ℂ))‖) *
            ‖(fun s : ShellIx n L => (tf (promAt T0 st₁) σs ov (z.take (j * L) ++ s.1) : ℂ)) -
             (fun s : ShellIx n L => (tf (promAt T0 st₀) σs ov (z.take (j * L) ++ s.1) : ℂ))‖) ≤
          (4 * M * C_q1 * ((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b)) *
            ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ)) := by
        have hsum_xy : ‖(fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1)) -
              (fun s : ShellIx n L => (tf (promAt T0 st₀) σs ov (z.take (j * L) ++ s.1) : ℂ))‖ +
            ‖(fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) -
              (fun s : ShellIx n L => (tf (promAt T0 st₁) σs ov (z.take (j * L) ++ s.1) : ℂ))‖ ≤
            4 * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y ∧ (z.take (j * L)).length + L ≤ y.length),
              dpow n ((1 - σ) * ((y.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) := by
          have h0 := (hpi_le ((fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1)) -
              (fun s : ShellIx n L => (tf (promAt T0 st₀) σs ov (z.take (j * L) ++ s.1) : ℂ)))).trans hsh_z0
          have h1 := (hpi_le ((fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) -
              (fun s : ShellIx n L => (tf (promAt T0 st₁) σs ov (z.take (j * L) ++ s.1) : ℂ)))).trans hsh_z1
          linarith
        have hy_le := (hpi_le ((fun s : ShellIx n L => (tf (promAt T0 st₁) σs ov (z.take (j * L) ++ s.1) : ℂ)) -
            (fun s : ShellIx n L => (tf (promAt T0 st₀) σs ov (z.take (j * L) ++ s.1) : ℂ)))).trans hsh_q
        have hprod_sh : dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
            ((∑ y ∈ S.filter (fun y => z.take (j * L) <+: y ∧ (z.take (j * L)).length + L ≤ y.length),
              dpow n ((1 - σ) * ((y.length - ((z.take (j * L)).length + L) : ℕ) : ℝ))) *
              dpow n ((1 - σ) * ((q.length - ((z.take (j * L)).length + L) : ℕ) : ℝ))) ≤
            ((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b) *
              ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ)) := by
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine (Finset.sum_le_sum fun y hy => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun _ _ _ =>
              mul_nonneg (by positivity) (dpow_nonneg n _))
          obtain ⟨_, hry, hylen⟩ := Finset.mem_filter.mp hy
          have hule : unionLen [z, q, y] ≤
              (k * L + (y.length - ((z.take (j * L)).length + L)) +
                (q.length - ((z.take (j * L)).length + L))) + (3 * L + Blast L b) := by
            have h1 := unionLen_triple_le_of_prefixes (List.take_prefix (j * L) z) hrq
              (List.take_prefix (j * L) z) hry
            omega
          rw [← mul_assoc, ← dpow_add, ← dpow_add,
            show (1 - σ) * ((k * L : ℕ) : ℝ) +
                (1 - σ) * ((y.length - ((z.take (j * L)).length + L) : ℕ) : ℝ) +
                (1 - σ) * ((q.length - ((z.take (j * L)).length + L) : ℕ) : ℝ) =
                (1 - σ) * ((k * L + (y.length - ((z.take (j * L)).length + L)) +
                  (q.length - ((z.take (j * L)).length + L)) : ℕ) : ℝ) by push_cast; ring]
          exact dpow_shift_le (n := n) hd (α := 1 - σ) (by linarith) (by linarith) hule
        calc dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (M * (‖_‖ + ‖_‖) * ‖_‖)
            ≤ dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
                (M * (4 * _) * (C_q1 * _)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hsum_xy hM0)
                  hy_le (norm_nonneg _) (mul_nonneg hM0 (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => dpow_nonneg n _))))
                  (dpow_nonneg n _)
          _ = (4 * M * C_q1) * (dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (_ * _)) := by ring
          _ ≤ (4 * M * C_q1) * (((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b) * _) :=
                mul_le_mul_of_nonneg_left hprod_sh (by positivity)
          _ = _ := by ring
      have hpow_eq : ((n + 1 : ℕ) : ℝ) ^ L * ((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b) =
          ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b) := by rw [← pow_add]; congr 1; omega
      calc _ ≤ (((n + 1 : ℕ) : ℝ) ^ L * U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ))) * _ :=
            mul_le_mul_of_nonneg_right (hUer1 j hj) (norm_nonneg _)
        _ ≤ (((n + 1 : ℕ) : ℝ) ^ L * U_tail) *
              (dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
                (M * ∑ s : ShellIx n L, _ + M * (‖_‖ + ‖_‖) * ‖_‖)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmix (dpow_nonneg n _)) (by positivity)
        _ = (((n + 1 : ℕ) : ℝ) ^ L * U_tail) *
              (dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (M * ∑ s : ShellIx n L, _) +
               dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (M * (‖_‖ + ‖_‖) * ‖_‖)) := by rw [mul_add]
        _ ≤ (((n + 1 : ℕ) : ℝ) ^ L * U_tail) *
              ((M * C_z7 * ((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b)) * ∑ y ∈ S, _ +
               (4 * M * C_q1 * ((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b)) * ∑ y ∈ S, _) :=
            mul_le_mul_of_nonneg_left (add_le_add hsub1 hsub2) (by positivity)
        _ = ((M * C_z7 + 4 * M * C_q1) * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
              ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ)) := by
            rw [← hpow_eq]; ring
    · have heq_st : ∀ s : ShellIx n L,
          z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1) =
            z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1) ∧
          tf (promAt T0 st₁) σs ov (z.take (j * L) ++ s.1) =
            tf (promAt T0 st₀) σs ov (z.take (j * L) ++ s.1) := fun s =>
        z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := ov)
          hr_reg s.2 hr_nb hr_ne
          (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hov_dvd)
          (fun h => hrq ((List.prefix_append _ _).trans h))
      have hf1 : (fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) =
          (fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1)) :=
        funext fun s => (heq_st s).1
      have hf2 : (fun s : ShellIx n L => (tf (promAt T0 st₁) σs ov (z.take (j * L) ++ s.1) : ℂ)) =
          (fun s : ShellIx n L => (tf (promAt T0 st₀) σs ov (z.take (j * L) ++ s.1) : ℂ)) :=
        funext fun s => congrArg Complex.ofReal (heq_st s).2
      rw [hf1, hf2, sub_self, norm_zero, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
  · push Not at hreg
    have hjk : j = k := by omega
    have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
    obtain ⟨hAB, hAC, hAD⟩ := hlC_all_eq hnr
    rw [hjk, hAC, ← hAB, hAD, sub_self, sub_self, sub_self, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)

/-- Case `(c)` bound (5): `‖∇_q (z4C ov - k3COrig ov)‖ ≤ C₅ ∑_{y∈S} d^{-(1-ε)|[z,q,y]|}` (`¬ (a <+: z)`). -/
private lemma caseC_bound5 (hd : 2 ≤ n + 1) (hK1r : IfK1OfReal n) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {ε σ r_eff M M_last C_z7 C_K6 C_abs1 C_abs2 : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hσ1 : σ < 1) (hσε : σ < ε)
    (hr : 0 < r_eff) (hr_le : r_eff ≤ 2) (hM0 : 0 ≤ M) (hMl0 : 0 ≤ M_last)
    (hCz7 : 0 ≤ C_z7) (hCK6 : 0 ≤ C_K6) (hCabs1 : 0 ≤ C_abs1) (hCabs2 : 0 ≤ C_abs2)
    (habs1 : ∀ m : ℕ, (1 + (m : ℝ)) ^ 1 * dpow n ((1 - σ) * (m : ℝ)) ≤ C_abs1 * dpow n ((1 - ε) * (m : ℝ)))
    (habs2 : ∀ m : ℕ, (1 + (m : ℝ)) ^ 2 * dpow n ((1 - σ) * (m : ℝ)) ≤ C_abs2 * dpow n ((1 - ε) * (m : ℝ)))
    (hsand_w : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| < r_eff / 8)
    (hlC_bdd : ∀ s : PTree n, s.mx ≤ Blast L b → ∀ (σs : Pos n → Bool) (γ : Pos n),
      γ ∈ nodes s → |lastC s σs γ| ≤ M_last)
    (hblkA : ∀ (τ : Pos n → Bool) (s : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) (ball (neut n L) r_eff) ∧
      (∀ x ∈ ball (neut n L) r_eff, ‖blkA (𝕜 := ℂ) L (extV x) τ s‖ ≤ dpow n ((1 - σ) * (L : ℝ))) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) x‖ ≤ M)
    (hblkC : ∀ (τ : Pos n → Bool) (γ : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) (ball (neut n L) r_eff) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) x‖ ≤ M)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ} {st σs : Pos n → Bool} {σu : Bool}
    {a q z : Pos n} {w : ℂ}
    (hq_leaf : q ∈ leaves (shortAt b T0 (stoppedFn L b T0 W θ)))
    (hroot : isRegOf L b T0 (stoppedFn L b T0 W θ) [] = true)
    (hov_dvd : L ∣ a.length) (hnot_az : ¬ (a <+: z))
    (hk6_z : ∀ st' : Pos n → Bool,
      |k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) (some (a, pN n)) σu σs z| ≤
        C_K6 * dpow n ((1 - ε) * (z.length : ℝ)))
    (hk6_q : ‖nablaQ (fun st' => (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false))
        (some (a, pN n)) σu σs z : ℂ)) st q‖ ≤ C_K6 * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)))
    (hball : ∀ st' : Pos n → Bool, ∀ v : Pos n, isRegOf L b T0 (stoppedFn L b T0 W θ) v = true →
      NotBelowOv (some (a, pN n)) v → v ≠ a →
      (fun s : ShellIx n L => (tf (promAt T0 st') σs (some (a, pN n)) (v ++ s.1) : ℂ)) ∈ ball (neut n L) (r_eff / 2) ∧
      (fun s : ShellIx n L => z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w (v ++ s.1)) ∈
        ball (neut n L) (r_eff / 2))
    (hz5_est : ∀ st' : Pos n → Bool, ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u →
      NotBelowOv (some (a, pN n)) u →
      ‖z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w u -
          (tf (promAt T0 st') σs (some (a, pN n)) u : ℂ)‖ ≤
        |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
          ∑ y ∈ (stopSet L b T0 W θ).filter (fun y => u <+: y),
            dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)))
    (hZ7 : ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv (some (a, pN n)) u → u <+: q →
      (‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w u) st q‖ +
        ‖nablaQ (fun st' => (tf (promAt T0 st') σs (some (a, pN n)) u : ℂ)) st q‖ ≤
          C_z7 * dpow n ((1 - σ) * (unionLenFrom u [q] : ℝ))) ∧
      (‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w u -
          (tf (promAt T0 st') σs (some (a, pN n)) u : ℂ)) st q‖ ≤
        C_z7 * ∑ y ∈ (stopSet L b T0 W θ).filter (fun y => u <+: y),
          dpow n ((1 - σ) * (unionLenFrom u [q, y] : ℝ)))) :
    let stopped := stoppedFn L b T0 W θ
    let S := stopSet L b T0 W θ
    let ov := some (a, pN n)
    let U_tail := max 1 (max M M_last)
    let C_q1 := max C_z7 (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b))
    let C2 := max (U_tail * ((n + 1 : ℕ) : ℝ) ^ (Blast L b) + C_K6)
      (2 * M * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * C_abs1)
    let C4 := max (2 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * Blast L b))
      (M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * C_abs1)
    let C5_main := ((M * C_z7 + 4 * M * C_q1 + 4 * M * M * C_q1) * U_tail *
      ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) * C_abs2
    let C5 := max (C4 + C_K6) (max (2 * C2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) C5_main)
    ‖nablaQ (fun st' => z4C L b T0 stopped st' ov σu σs w z -
        (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) ov σu σs z : ℂ)) st q‖ ≤
      C5 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by
  intro stopped S ov U_tail C_q1 C2 C4 C5_main C5
  have hUt1 : 1 ≤ U_tail := le_max_left _ _
  have hMU : M ≤ U_tail := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMlU : M_last ≤ U_tail := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCq1_0 : 0 ≤ C_q1 := le_trans hCz7 (le_max_left _ _)
  have hC2_0 : 0 ≤ C2 := le_trans (by positivity) (le_max_left _ _)
  have hC4_0 : 0 ≤ C4 := le_trans (by positivity) (le_max_left _ _)
  have hC5_0 : 0 ≤ C5 := le_trans (by positivity) (le_max_left _ _)
  let st₁ := Function.update st q true
  let st₀ := Function.update st q false
  by_cases hex : ∃ y ∈ S, y <+: z ∨ y <+: q
  · obtain ⟨y, hyS, hyzq⟩ := hex
    have h4 := caseC_bound4 (σu := σu) hd hL hb hε hε1 hσ hσ1 hσε hr hr_le hM0 hMl0 hCz7 hCabs1 habs1
      hlC_bdd hblkA hblkC hbal hq_leaf hroot hov_dvd hnot_az hball (fun u hu hru hnb huq => (hZ7 u hu hru hnb huq).1)
    have hsplit : nablaQ (fun st' => z4C L b T0 stopped st' ov σu σs w z -
        (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) ov σu σs z : ℂ)) st q =
        nablaQ (fun st' => z4C L b T0 stopped st' ov σu σs w z) st q -
        nablaQ (fun st' => (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) ov σu σs z : ℂ)) st q := by
      dsimp only [nablaQ]; ring
    rw [hsplit]
    have htri := (norm_sub_le _ _).trans (add_le_add h4 hk6_q)
    have hueq : unionLen [z, q, y] = unionLen [z, q] := by
      rcases hyzq with hyz | hyq
      · exact unionLen_triple_eq_pair_of_prefix_first hyz
      · exact unionLen_triple_eq_pair_of_prefix_second hyq
    have hsum : dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) ≤
        ∑ y' ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y'] : ℝ)) := by
      rw [← hueq]
      exact Finset.single_le_sum (f := fun y' => dpow n ((1 - ε) * (unionLen [z, q, y'] : ℝ)))
        (fun y' _ => dpow_nonneg n _) hyS
    have hC_le : C4 + C_K6 ≤ C5 := le_max_left _ _
    calc _ ≤ (C4 + C_K6) * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := by linarith
      _ ≤ C5 * ∑ y' ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y'] : ℝ)) :=
          mul_le_mul hC_le hsum (dpow_nonneg n _) hC5_0
  · push Not at hex
    have hnoz : ∀ y ∈ S, ¬ (y <+: z) := fun y hy => (hex y hy).1
    let k := blkSteps L (isRegOf L b T0 stopped) z
    obtain ⟨hkL, hreg_lt, hterm⟩ := blkSteps_spec hL (isRegOf L b T0 stopped) z
    have hk_def : k = blkSteps L (isRegOf L b T0 stopped) z := rfl
    rw [← hk_def] at hkL hreg_lt hterm
    by_cases hlastq : isRegOf L b T0 stopped (z.take (k * L)) = false ∧ z.take (k * L) <+: q
    · obtain ⟨hnr_k, hrkq⟩ := hlastq
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by omega
        rw [hk0, Nat.zero_mul, List.take_zero, hroot] at hnr_k; cases hnr_k
      obtain ⟨⟨su, hsu, hmx⟩, _⟩ := last_piece_sub_le_Blast hL hb hbal hk1 hkL (hreg_lt (k - 1) (by omega)) hnr_k
      have hq_eq : z.take (k * L) ++ q.drop (z.take (k * L)).length = q := by obtain ⟨t, rfl⟩ := hrkq; simp
      have hq_len_le : q.length - (z.take (k * L)).length ≤ Blast L b := by
        have := length_le_mx_of_mem_leaves ((mem_leaves_of_sub hsu).1 (by rwa [hq_eq]))
        rw [List.length_drop] at this; omega
      have hb1 := caseC_bound2 (σu := σu) hd hK1r hL hb hε hε1 hσ hσ1 hσε hr hr_le hM0 hMl0 hCK6 hCabs1 habs1
        hsand_w hlC_bdd hblkA hblkC hbal hroot hov_dvd hnot_az (hk6_z st₁) (hball st₁) (hz5_est st₁)
      have hb0 := caseC_bound2 (σu := σu) hd hK1r hL hb hε hε1 hσ hσ1 hσε hr hr_le hM0 hMl0 hCK6 hCabs1 habs1
        hsand_w hlC_bdd hblkA hblkC hbal hroot hov_dvd hnot_az (hk6_z st₀) (hball st₀) (hz5_est st₀)
      have hshift_sum : ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) ≤
          ((n + 1 : ℕ) : ℝ) ^ (Blast L b) * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have hule : unionLen [z, q, y] ≤ unionLen [z, y] + Blast L b := by
          have := unionLen_triple_last_piece (List.take_prefix (k * L) z) hrkq (y := y); omega
        exact dpow_shift_le (n := n) hd (α := 1 - ε) (by linarith) (by linarith) hule
      have hC_le : 2 * C2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b) ≤ C5 :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      calc ‖nablaQ (fun st' => z4C L b T0 stopped st' ov σu σs w z -
              (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) ov σu σs z : ℂ)) st q‖
          ≤ _ := norm_sub_le _ _
        _ ≤ (2 * C2) * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := by linarith
        _ ≤ (2 * C2) * (((n + 1 : ℕ) : ℝ) ^ (Blast L b) *
              ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) :=
              mul_le_mul_of_nonneg_left hshift_sum (by positivity)
        _ = (2 * C2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) *
              ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by ring
        _ ≤ C5 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) :=
              mul_le_mul_of_nonneg_right hC_le (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
    · have hnotq : isRegOf L b T0 stopped (z.take (k * L)) = false → ¬ (z.take (k * L) <+: q) :=
        fun h1 h2 => hlastq ⟨h1, h2⟩
      obtain ⟨hnodes_u, hsub_u⟩ := mem_nodes_actT_update_iff (st := st) hL hb hroot hnotq
      obtain ⟨hnodes_p1, hsub_p1⟩ := mem_nodes_actT_iff_promAt_of_no_stop (st := st₁) hL hb hbal hroot hnoz
      obtain ⟨hnodes_p0, hsub_p0⟩ := mem_nodes_actT_iff_promAt_of_no_stop (st := st₀) hL hb hbal hroot hnoz
      rw [← hk_def] at hsub_u hsub_p1 hsub_p0
      by_cases hz : z ∈ nodes (actT b T0 stopped st₁)
      · have hz0 : z ∈ nodes (actT b T0 stopped st₀) := hnodes_u.1 hz
        have hzp1 : z ∈ nodes (promAt T0 st₁) := hnodes_p1.1 hz
        have hzp0 : z ∈ nodes (promAt T0 st₀) := hnodes_p0.1 hz0
        obtain ⟨hz_len, hlC_le1⟩ := z_length_and_lC_le (σu := σu) (σs := σs) hL hb hMl0 hlC_bdd hbal hroot hz
        obtain ⟨_, hlC_le0⟩ := z_length_and_lC_le (σu := σu) (σs := σs) hL hb hMl0 hlC_bdd hbal hroot hz0
        rw [← hk_def] at hz_len hlC_le1 hlC_le0
        dsimp only [nablaQ]
        rw [z4C_eq_prod_fac hL hz (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hnot_az),
          z4C_eq_prod_fac hL hz0 (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hnot_az),
          k3C_eq_prod_fac hK1r hL hzp1 hnoz (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hnot_az),
          k3C_eq_prod_fac hK1r hL hzp0 hnoz (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hnot_az)]
        let U : ℕ → ℝ := fun j => if j < k then dpow n ((1 - σ) * (L : ℝ)) else U_tail
        obtain ⟨hU0, _, hUer1, hUer2⟩ := U_prod_bounds (n := n) (L := L) (k := k) hd hσ hσ1 hUt1
        have hsub_ball : ball (neut n L) (r_eff / 2) ⊆ ball (neut n L) r_eff := ball_subset_ball (by linarith)
        let A := z4Fac L b T0 stopped st₁ ov σu σs w z k
        let B := z4Fac L b T0 stopped st₀ ov σu σs w z k
        let C := f0Fac L b T0 stopped st₁ ov σu σs z k
        let D := f0Fac L b T0 stopped st₀ ov σu σs z k
        have hlC_all_eq : isRegOf L b T0 stopped (z.take (k * L)) = false →
            A k = B k ∧ A k = C k ∧ A k = D k := fun hnr => by
          have hs1 : (actT b T0 stopped st₁).sub (z.take (k * L)) = (actT b T0 stopped st₀).sub (z.take (k * L)) := hsub_u hnr
          have hs2 : (actT b T0 stopped st₁).sub (z.take (k * L)) = (promAt T0 st₁).sub (z.take (k * L)) := hsub_p1 hnr
          have hs3 : (actT b T0 stopped st₀).sub (z.take (k * L)) = (promAt T0 st₀).sub (z.take (k * L)) := hsub_p0 hnr
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [A, B, z4Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr]), if_neg (lt_irrefl k), if_neg (by simp [hnr])]
            congr 1; unfold lC; rw [hs1]
          · dsimp only [A, C, z4Fac, f0Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr]), if_neg (lt_irrefl k), if_neg (by simp [hnr])]
            congr 1; unfold lC; rw [hs2]
          · dsimp only [A, D, z4Fac, f0Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr]), if_neg (lt_irrefl k), if_neg (by simp [hnr])]
            congr 1; unfold lC; rw [hs1.trans hs3]
        have hABCD_le : (∀ j < k + 1, ‖A j‖ ≤ U j) ∧ (∀ j < k + 1, ‖B j‖ ≤ U j) ∧
            (∀ j < k + 1, ‖C j‖ ≤ U j) ∧ (∀ j < k + 1, ‖D j‖ ≤ U j) := by
          have hnorm_z4 : ∀ (st' : Pos n → Bool),
              (isRegOf L b T0 stopped (z.take (k * L)) = false →
                ‖(lC (actT b T0 stopped st') σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ)‖ ≤ M_last) →
              ∀ j < k + 1, ‖z4Fac L b T0 stopped st' ov σu σs w z k j‖ ≤ U j := by
            intro st' hlC' j hj
            have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj
            by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
            · rw [z4Fac_eq_blkFac hj_le hreg]
              have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
                rcases hreg with hlt | hrk
                · exact hreg_lt j hlt
                · rcases lt_or_eq_of_le hj_le with hlt | rfl
                  · exact hreg_lt j hlt
                  · exact hrk
              have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
              exact (blkFac_props hM0 hMU hr hblkA hblkC).2.1 _ (hsub_ball (hball st' _ hr_reg
                (fun a' pa' h ⟨h1, _⟩ => by cases h; exact hnot_ar h1)
                (fun h => hnot_ar (h ▸ List.prefix_rfl))).2)
            · push Not at hreg
              have hjk : j = k := by omega
              have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
              rw [hjk, show U k = U_tail by simp [U]]
              dsimp only [z4Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr])]
              exact (hlC' hnr).trans hMlU
          have hnorm_f0 : ∀ (st' : Pos n → Bool),
              (isRegOf L b T0 stopped (z.take (k * L)) = false →
                ‖(lC (promAt T0 st') σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ)‖ ≤ M_last) →
              ∀ j < k + 1, ‖f0Fac L b T0 stopped st' ov σu σs z k j‖ ≤ U j := by
            intro st' hlC' j hj
            have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj
            by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
            · rw [f0Fac_eq_blkFac hj_le hreg]
              have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
                rcases hreg with hlt | hrk
                · exact hreg_lt j hlt
                · rcases lt_or_eq_of_le hj_le with hlt | rfl
                  · exact hreg_lt j hlt
                  · exact hrk
              have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
              exact (blkFac_props hM0 hMU hr hblkA hblkC).2.1 _ (hsub_ball (hball st' _ hr_reg
                (fun a' pa' h ⟨h1, _⟩ => by cases h; exact hnot_ar h1)
                (fun h => hnot_ar (h ▸ List.prefix_rfl))).1)
            · push Not at hreg
              have hjk : j = k := by omega
              have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
              rw [hjk, show U k = U_tail by simp [U]]
              dsimp only [f0Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr])]
              exact (hlC' hnr).trans hMlU
          refine ⟨hnorm_z4 st₁ hlC_le1, hnorm_z4 st₀ hlC_le0,
            hnorm_f0 st₁ (fun hnr => by unfold lC; rw [← hsub_p1 hnr]; exact hlC_le1 hnr),
            hnorm_f0 st₀ (fun hnr => by unfold lC; rw [← hsub_p0 hnr]; exact hlC_le0 hnr)⟩
        -- Factor-level bounds for `j ∈ range (k + 1)`
        have hAC_BD_j : ∀ j < k + 1,
            ‖A j - C j‖ ≤ (2 * M) * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y ∧ (z.take (j * L)).length + L ≤ y.length),
              dpow n ((1 - σ) * ((y.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) ∧
            ‖B j - D j‖ ≤ (2 * M) * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y ∧ (z.take (j * L)).length + L ≤ y.length),
              dpow n ((1 - σ) * ((y.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) := by
          intro j hj
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj
          by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
          · have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
              rcases hreg with hlt | hrk
              · exact hreg_lt j hlt
              · rcases lt_or_eq_of_le hj_le with hlt | rfl
                · exact hreg_lt j hlt
                · exact hrk
            have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
            have hbp := blkFac_props (σ := σ) (U_tail := U_tail) (z := z) (k := k) (j := j)
              (σu := σu) (σs := σs) hM0 hMU hr hblkA hblkC
            have hstep : ∀ st' : Pos n → Bool,
                ‖z4Fac L b T0 stopped st' ov σu σs w z k j - f0Fac L b T0 stopped st' ov σu σs z k j‖ ≤
                  (2 * M) * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y ∧ (z.take (j * L)).length + L ≤ y.length),
                    dpow n ((1 - σ) * ((y.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) := by
              intro st'
              rw [z4Fac_eq_blkFac hj_le hreg, f0Fac_eq_blkFac hj_le hreg]
              have hb_j := hball st' _ hr_reg
                (fun a' pa' h ⟨h1, _⟩ => by cases h; exact hnot_ar h1)
                (fun h => hnot_ar (h ▸ List.prefix_rfl))
              have hc1 := c1_diff_bound hbp.1 hbp.2.2.1 (hsub_ball hb_j.2) (hsub_ball hb_j.1)
              have hpi : ‖(fun s : ShellIx n L => z4f L b T0 stopped st' ov σs w (z.take (j * L) ++ s.1)) -
                  (fun s : ShellIx n L => (tf (promAt T0 st') σs ov (z.take (j * L) ++ s.1) : ℂ))‖ ≤
                  ∑ s : ShellIx n L, ‖z4f L b T0 stopped st' ov σs w (z.take (j * L) ++ s.1) -
                    (tf (promAt T0 st') σs ov (z.take (j * L) ++ s.1) : ℂ)‖ := by
                rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
                intro s; exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
              have hsh := shell_z5_sum_le hd hL hb hσ hσ1 hr_le hsand_w hbal hov_dvd hr_reg hnot_ar (hz5_est st')
              calc _ ≤ M * _ := hc1
                _ ≤ M * _ := mul_le_mul_of_nonneg_left hpi hM0
                _ ≤ M * (2 * _) := mul_le_mul_of_nonneg_left hsh hM0
                _ = (2 * M) * _ := by ring
            exact ⟨hstep st₁, hstep st₀⟩
          · push Not at hreg
            have hjk : j = k := by omega
            have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
            obtain ⟨hAB, hAC, hAD⟩ := hlC_all_eq hnr
            rw [hjk]
            have h0 : 0 ≤ (2 * M) * ∑ y ∈ S.filter (fun y => z.take (k * L) <+: y ∧ (z.take (k * L)).length + L ≤ y.length),
                dpow n ((1 - σ) * ((y.length - ((z.take (k * L)).length + L) : ℕ) : ℝ)) :=
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
            exact ⟨by rw [hAC, sub_self, norm_zero]; exact h0,
              by rw [← hAB, hAD, sub_self, norm_zero]; exact h0⟩
        have hAB_CD_l : ∀ l < k + 1,
            ‖A l - B l‖ ≤ (if z.take (l * L) <+: q then
              (M * C_q1) * dpow n ((1 - σ) * ((q.length - ((z.take (l * L)).length + L) : ℕ) : ℝ)) else 0) ∧
            ‖C l - D l‖ ≤ (if z.take (l * L) <+: q then
              (M * C_q1) * dpow n ((1 - σ) * ((q.length - ((z.take (l * L)).length + L) : ℕ) : ℝ)) else 0) := by
          intro l hl
          have hl_le : l ≤ k := Nat.lt_succ_iff.mp hl
          by_cases hreg : l < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
          · have hr_reg : isRegOf L b T0 stopped (z.take (l * L)) = true := by
              rcases hreg with hlt | hrk
              · exact hreg_lt l hlt
              · rcases lt_or_eq_of_le hl_le with hlt | rfl
                · exact hreg_lt l hlt
                · exact hrk
            have hnot_ar : ¬ (a <+: z.take (l * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
            have hr_nb : NotBelowOv ov (z.take (l * L)) := fun a' pa' h ⟨h1, _⟩ => by
              dsimp only [ov] at h; cases h; exact hnot_ar h1
            have hr_ne : ∀ a' pa', ov = some (a', pa') → z.take (l * L) ≠ a' := fun a' pa' h heq => by
              dsimp only [ov] at h; cases h; exact hnot_ar (heq ▸ List.prefix_rfl)
            have hbp := blkFac_props (σ := σ) (U_tail := U_tail) (z := z) (k := k) (j := l)
              (σu := σu) (σs := σs) hM0 hMU hr hblkA hblkC
            have hsh := shell_q_sum_le hd hL hb hσ hσ1 hr hr_le hCz7 hbal hq_leaf hr_reg hr_nb hr_ne
              (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hov_dvd)
              (fun st' => hball st' _ hr_reg hr_nb (hr_ne a (pN n) rfl))
              (fun u hu hru hnb huq => (hZ7 u hu hru hnb huq).1)
            have hcombine : ∀ (f1 f0 : ShellIx n L → ℂ),
                f1 ∈ ball (neut n L) (r_eff / 2) → f0 ∈ ball (neut n L) (r_eff / 2) →
                (∑ s : ShellIx n L, ‖f1 s - f0 s‖ ≤ if z.take (l * L) <+: q then
                  C_q1 * dpow n ((1 - σ) * ((q.length - ((z.take (l * L)).length + L) : ℕ) : ℝ)) else 0) →
                ‖blkFac L σu σs z k l f1 - blkFac L σu σs z k l f0‖ ≤
                  if z.take (l * L) <+: q then
                    (M * C_q1) * dpow n ((1 - σ) * ((q.length - ((z.take (l * L)).length + L) : ℕ) : ℝ))
                  else 0 := by
              intro f1 f0 hf1 hf0 hsum
              have hc1 := c1_diff_bound hbp.1 hbp.2.2.1 (hsub_ball hf1) (hsub_ball hf0)
              have hpi : ‖f1 - f0‖ ≤ ∑ s : ShellIx n L, ‖f1 s - f0 s‖ := by
                rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
                intro s; exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
              split_ifs at hsum ⊢
              · calc _ ≤ M * _ := hc1
                  _ ≤ M * _ := mul_le_mul_of_nonneg_left hpi hM0
                  _ ≤ M * (C_q1 * _) := mul_le_mul_of_nonneg_left hsum hM0
                  _ = (M * C_q1) * _ := by ring
              · exact hc1.trans ((mul_le_mul_of_nonneg_left (hpi.trans hsum) hM0).trans (by simp))
            constructor
            · dsimp only [A, B]; rw [z4Fac_eq_blkFac hl_le hreg, z4Fac_eq_blkFac hl_le hreg]
              exact hcombine _ _ (hball st₁ _ hr_reg hr_nb (hr_ne a (pN n) rfl)).2
                (hball st₀ _ hr_reg hr_nb (hr_ne a (pN n) rfl)).2 hsh.1
            · dsimp only [C, D]; rw [f0Fac_eq_blkFac hl_le hreg, f0Fac_eq_blkFac hl_le hreg]
              exact hcombine _ _ (hball st₁ _ hr_reg hr_nb (hr_ne a (pN n) rfl)).1
                (hball st₀ _ hr_reg hr_nb (hr_ne a (pN n) rfl)).1 hsh.2
          · push Not at hreg
            have hlk : l = k := by omega
            have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
            obtain ⟨hAB, hAC, hAD⟩ := hlC_all_eq hnr
            rw [hlk]
            have h0 : 0 ≤ if z.take (k * L) <+: q then
                (M * C_q1) * dpow n ((1 - σ) * ((q.length - ((z.take (k * L)).length + L) : ℕ) : ℝ)) else 0 := by
              split_ifs
              · exact mul_nonneg (by positivity) (dpow_nonneg n _)
              · exact le_rfl
            exact ⟨by rw [hAB, sub_self, norm_zero]; exact h0,
              by rw [← hAC, hAD, sub_self, norm_zero]; exact h0⟩
        -- Single-sum bound for `j ∈ range (k + 1)`
        have hsingle_j : ∀ j ∈ range (k + 1),
            (∏ i ∈ (range (k + 1)).erase j, U i) * ‖(A j - C j) - (B j - D j)‖ ≤
              ((M * C_z7 + 4 * M * C_q1) * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
                ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ)) :=
          fun j hj => caseC_bound5_single (M_last := M_last) (σu := σu) hd hL hb hσ hσ1 hr hr_le
            hM0 hCz7 hsand_w hblkA hblkC hbal hq_leaf hov_dvd hnot_az hreg_lt hz_len
            hball hz5_est hZ7 hlC_all_eq hj
        -- Double-sum bound for `j ∈ range (k + 1), l ∈ (range (k + 1)).erase j`
        have hdouble_jl : ∀ j ∈ range (k + 1), ∀ l ∈ (range (k + 1)).erase j,
            (∏ i ∈ ((range (k + 1)).erase j).erase l, U i) *
              (‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖) ≤
            (4 * M * M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
              ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ)) := by
          intro j hj l hl
          have hj_lt : j < k + 1 := Finset.mem_range.mp hj
          have hl_lt : l < k + 1 := Finset.mem_range.mp (Finset.mem_of_mem_erase hl)
          obtain ⟨hAC, hBD⟩ := hAC_BD_j j hj_lt
          obtain ⟨hAB, hCD⟩ := hAB_CD_l l hl_lt
          by_cases hlq : z.take (l * L) <+: q
          · rw [if_pos hlq] at hAB hCD
            have hl_ge : (z.take (l * L)).length + L ≤ q.length := by
              have hl_le : l ≤ k := Nat.lt_succ_iff.mp hl_lt
              by_cases hrl : isRegOf L b T0 stopped (z.take (l * L)) = true
              · obtain ⟨_, sv', hsv', hmn'⟩ := shortAt_prefix_mn_of_isReg hL hb hrl
                have hq_eq : z.take (l * L) ++ q.drop (z.take (l * L)).length = q := by obtain ⟨t, rfl⟩ := hlq; simp
                have h1 := mn_le_length_of_mem_leaves sv' _ ((mem_leaves_of_sub hsv').1 (by rwa [hq_eq]))
                rw [List.length_drop] at h1; have := hlq.length_le; omega
              · exfalso
                rcases lt_or_eq_of_le hl_le with hlt | rfl
                · exact hrl (hreg_lt l hlt)
                · exact hnotq (Bool.eq_false_iff.mpr hrl) hlq
            have hprod_sh : dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
                ((∑ y ∈ S.filter (fun y => z.take (j * L) <+: y ∧ (z.take (j * L)).length + L ≤ y.length),
                  dpow n ((1 - σ) * ((y.length - ((z.take (j * L)).length + L) : ℕ) : ℝ))) *
                  dpow n ((1 - σ) * ((q.length - ((z.take (l * L)).length + L) : ℕ) : ℝ))) ≤
                ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) *
                  ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ)) := by
              rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
              refine (Finset.sum_le_sum fun y hy => ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun _ _ _ =>
                  mul_nonneg (by positivity) (dpow_nonneg n _))
              obtain ⟨_, hry, hylen⟩ := Finset.mem_filter.mp hy
              have hule : unionLen [z, q, y] ≤
                  (k * L + (y.length - ((z.take (j * L)).length + L)) +
                    (q.length - ((z.take (l * L)).length + L))) + (2 * L + Blast L b) := by
                have h1 := unionLen_triple_le_of_prefixes (List.take_prefix (l * L) z) hlq
                  (List.take_prefix (j * L) z) hry
                omega
              rw [← mul_assoc, ← dpow_add, ← dpow_add,
                show (1 - σ) * ((k * L : ℕ) : ℝ) +
                    (1 - σ) * ((y.length - ((z.take (j * L)).length + L) : ℕ) : ℝ) +
                    (1 - σ) * ((q.length - ((z.take (l * L)).length + L) : ℕ) : ℝ) =
                    (1 - σ) * ((k * L + (y.length - ((z.take (j * L)).length + L)) +
                      (q.length - ((z.take (l * L)).length + L)) : ℕ) : ℝ) by push_cast; ring]
              exact dpow_shift_le (n := n) hd (α := 1 - σ) (by linarith) (by linarith) hule
            have hpow_eq : ((n + 1 : ℕ) : ℝ) ^ (2 * L) * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) =
                ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b) := by rw [← pow_add]; congr 1; omega
            have hpair : ‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖ ≤
                (4 * M * M * C_q1) * ((∑ y ∈ S.filter (fun y => z.take (j * L) <+: y ∧ (z.take (j * L)).length + L ≤ y.length),
                  dpow n ((1 - σ) * ((y.length - ((z.take (j * L)).length + L) : ℕ) : ℝ))) *
                  dpow n ((1 - σ) * ((q.length - ((z.take (l * L)).length + L) : ℕ) : ℝ))) := by
              have h1 := mul_le_mul hAC hCD (norm_nonneg _)
                (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg n _))
              have h2 := mul_le_mul hAB hBD (norm_nonneg _) (mul_nonneg (by positivity) (dpow_nonneg n _))
              linarith
            calc _ ≤ (((n + 1 : ℕ) : ℝ) ^ (2 * L) * U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ))) *
                  ((4 * M * M * C_q1) * _) :=
                  mul_le_mul (hUer2 j hj l hl) hpair (by positivity) (mul_nonneg (by positivity) (dpow_nonneg n _))
              _ = (4 * M * M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L)) *
                  (dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * _) := by ring
              _ ≤ (4 * M * M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L)) *
                  (((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * _) :=
                  mul_le_mul_of_nonneg_left hprod_sh (by positivity)
              _ = (4 * M * M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
                  ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ)) := by rw [← hpow_eq]; ring
          · rw [if_neg hlq] at hAB hCD
            have hAB0 : ‖A l - B l‖ = 0 := le_antisymm hAB (norm_nonneg _)
            have hCD0 : ‖C l - D l‖ = 0 := le_antisymm hCD (norm_nonneg _)
            rw [hAB0, hCD0, mul_zero, zero_mul, add_zero, mul_zero]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
        -- Assemble via `prod_mixed_diff_bound` + `habs2`
        have htel := prod_mixed_diff_bound (k + 1) A B C D U hU0 hABCD_le.1 hABCD_le.2.1 hABCD_le.2.2.1 hABCD_le.2.2.2
        have hs1 := Finset.sum_le_sum hsingle_j
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs1
        have hs2 : ∑ j ∈ range (k + 1), ∑ l ∈ (range (k + 1)).erase j,
            (∏ i ∈ ((range (k + 1)).erase j).erase l, U i) *
              (‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖) ≤
            (((k + 1 : ℕ) : ℝ) ^ 2) * ((4 * M * M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
              ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ))) := by
          calc _ ≤ ∑ j ∈ range (k + 1), ∑ l ∈ (range (k + 1)).erase j,
                (4 * M * M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
                  ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ)) :=
                Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl => hdouble_jl j hj l hl
            _ ≤ ∑ j ∈ range (k + 1), ((k + 1 : ℕ) : ℝ) *
                ((4 * M * M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
                  ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ))) := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [Finset.sum_const, nsmul_eq_mul]
                have hcard : (((range (k + 1)).erase j).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
                  exact_mod_cast (Finset.card_erase_le.trans (by simp))
                exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg n _))
            _ = (((k + 1 : ℕ) : ℝ) ^ 2) * _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have hk1_le_sq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith
        have habs_sum : (((k + 1 : ℕ) : ℝ) ^ 2) * ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ)) ≤
            C_abs2 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          have hk_le_u : k ≤ unionLen [z, q, y] := by
            have h1 : k ≤ k * L := Nat.le_mul_of_pos_right k (by omega)
            have h2 := unionLen_ge_first z [q, y]; omega
          have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + (unionLen [z, q, y] : ℝ)) ^ 2 := by
            have h1 : ((k + 1 : ℕ) : ℝ) ≤ 1 + (unionLen [z, q, y] : ℝ) := by
              have : (k : ℝ) ≤ (unionLen [z, q, y] : ℝ) := by exact_mod_cast hk_le_u
              push_cast; linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
          exact (mul_le_mul_of_nonneg_right hsq (dpow_nonneg n _)).trans (habs2 (unionLen [z, q, y]))
        have hC_le : C5_main ≤ C5 := le_trans (le_max_right _ _) (le_max_right _ _)
        have htot : ‖(∏ j ∈ range (k + 1), A j - ∏ j ∈ range (k + 1), C j) -
              (∏ j ∈ range (k + 1), B j - ∏ j ∈ range (k + 1), D j)‖ ≤
            ((M * C_z7 + 4 * M * C_q1 + 4 * M * M * C_q1) * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
              ((((k + 1 : ℕ) : ℝ) ^ 2) * ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ))) := by
          have hs1' : ∑ j ∈ range (k + 1), (∏ i ∈ (range (k + 1)).erase j, U i) * ‖(A j - C j) - (B j - D j)‖ ≤
              (((k + 1 : ℕ) : ℝ) ^ 2) * (((M * C_z7 + 4 * M * C_q1) * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
                ∑ y ∈ S, dpow n ((1 - σ) * (unionLen [z, q, y] : ℝ))) :=
            hs1.trans (mul_le_mul_of_nonneg_right hk1_le_sq
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)))
          calc _ ≤ _ := htel
            _ ≤ _ := add_le_add hs1' hs2
            _ = _ := by ring
        calc _ ≤ _ := htot
          _ ≤ ((M * C_z7 + 4 * M * C_q1 + 4 * M * M * C_q1) * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
                (C_abs2 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) :=
                mul_le_mul_of_nonneg_left habs_sum (by positivity)
          _ = C5_main * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by dsimp [C5_main]; ring
          _ ≤ C5 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) :=
                mul_le_mul_of_nonneg_right hC_le (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
      · have hz0 : z ∉ nodes (actT b T0 stopped st₀) := fun h => hz (hnodes_u.2 h)
        have hzp1 : z ∉ nodes (promAt T0 st₁) := fun h => hz (hnodes_p1.2 h)
        have hzp0 : z ∉ nodes (promAt T0 st₀) := fun h => hz0 (hnodes_p0.2 h)
        have h1 : z4C L b T0 stopped st₁ ov σu σs w z = 0 := by unfold z4C; exact if_neg hz
        have h2 : k3C L (promAt T0 st₁) (isRegOf L b T0 (fun _ => false)) ov σu σs z = 0 := by unfold k3C; exact if_neg hzp1
        have h3 : z4C L b T0 stopped st₀ ov σu σs w z = 0 := by unfold z4C; exact if_neg hz0
        have h4 : k3C L (promAt T0 st₀) (isRegOf L b T0 (fun _ => false)) ov σu σs z = 0 := by unfold k3C; exact if_neg hzp0
        dsimp only [nablaQ]; rw [h1, h2, h3, h4, Complex.ofReal_zero, sub_self, norm_zero]
        exact mul_nonneg hC5_0 (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)

/-- Single-factor mixed difference bound for `caseC_bound6`. -/
private lemma caseC_bound6_single (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {σ r_eff M M_last C_z7 C_sw1 C_sw2 : ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) (hr : 0 < r_eff) (hr_le : r_eff ≤ 2)
    (hM0 : 0 ≤ M) (hCz7 : 0 ≤ C_z7) (hCsw1 : 0 ≤ C_sw1) (hCsw2 : 0 ≤ C_sw2)
    (hblkA : ∀ (τ : Pos n → Bool) (s : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) (ball (neut n L) r_eff) ∧
      (∀ x ∈ ball (neut n L) r_eff, ‖blkA (𝕜 := ℂ) L (extV x) τ s‖ ≤ dpow n ((1 - σ) * (L : ℝ))) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) x‖ ≤ M)
    (hblkC : ∀ (τ : Pos n → Bool) (γ : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) (ball (neut n L) r_eff) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) x‖ ≤ M)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ} {st σs : Pos n → Bool} {σu : Bool}
    {a q z : Pos n} {w : ℂ} {m k j : ℕ}
    (hq_leaf : q ∈ leaves (shortAt b T0 (stoppedFn L b T0 W θ)))
    (halen : a.length = m * L) (hnot_az : ¬ (a <+: z))
    (hreg_lt : ∀ i < k, isRegOf L b T0 (stoppedFn L b T0 W θ) (z.take (i * L)) = true)
    (hz_len : z.length ≤ k * L + Blast L b)
    (hball : ∀ st' : Pos n → Bool, ∀ ov' : Option (Pos n × ℝ), (ov' = none ∨ ov' = some (a, pN n)) →
      ∀ v : Pos n, isRegOf L b T0 (stoppedFn L b T0 W θ) v = true →
        NotBelowOv ov' v → (∀ a' pa', ov' = some (a', pa') → v ≠ a') →
        (fun s : ShellIx n L => (tf (promAt T0 st') σs ov' (v ++ s.1) : ℂ)) ∈ ball (neut n L) (r_eff / 2) ∧
        (fun s : ShellIx n L => z4f L b T0 (stoppedFn L b T0 W θ) st' ov' σs w (v ++ s.1)) ∈
          ball (neut n L) (r_eff / 2))
    (hZ7 : ∀ ov' : Option (Pos n × ℝ), (ov' = none ∨ ov' = some (a, pN n)) →
      ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv ov' u → u <+: q →
        ‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0 W θ) st' ov' σs w u) st q‖ +
          ‖nablaQ (fun st' => (tf (promAt T0 st') σs ov' u : ℂ)) st q‖ ≤
            C_z7 * dpow n ((1 - σ) * (unionLenFrom u [q] : ℝ)))
    (hsw1 : ∀ st' : Pos n → Bool, ∀ j ≤ m,
      ‖z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w (a.take (j * L)) -
          z4f L b T0 (stoppedFn L b T0 W θ) st' none σs w (a.take (j * L))‖ ≤
        C_sw1 * dpow n ((1 - 3 * σ / 8) * (((m - j) * L : ℕ) : ℝ)))
    (hsw2 : ∀ j ≤ m, a.take (j * L) <+: q →
      ‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w (a.take (j * L)) -
          z4f L b T0 (stoppedFn L b T0 W θ) st' none σs w (a.take (j * L))) st q‖ ≤
        C_sw2 * dpow n ((1 - σ) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ)))
    (hlC_all_eq : isRegOf L b T0 (stoppedFn L b T0 W θ) (z.take (k * L)) = false →
      z4Fac L b T0 (stoppedFn L b T0 W θ) (Function.update st q true) (some (a, pN n)) σu σs w z k k =
        z4Fac L b T0 (stoppedFn L b T0 W θ) (Function.update st q false) (some (a, pN n)) σu σs w z k k ∧
      z4Fac L b T0 (stoppedFn L b T0 W θ) (Function.update st q true) (some (a, pN n)) σu σs w z k k =
        z4Fac L b T0 (stoppedFn L b T0 W θ) (Function.update st q true) none σu σs w z k k ∧
      z4Fac L b T0 (stoppedFn L b T0 W θ) (Function.update st q true) (some (a, pN n)) σu σs w z k k =
        z4Fac L b T0 (stoppedFn L b T0 W θ) (Function.update st q false) none σu σs w z k k)
    (hj : j ∈ range (k + 1)) :
    let stopped := stoppedFn L b T0 W θ
    let ov := some (a, pN n)
    let U_tail := max 1 (max M M_last)
    let C_q1 := max C_z7 (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b))
    let U : ℕ → ℝ := fun i => if i < k then dpow n ((1 - σ) * (L : ℝ)) else U_tail
    let st₁ := Function.update st q true
    let st₀ := Function.update st q false
    (∏ i ∈ (range (k + 1)).erase j, U i) *
      ‖(z4Fac L b T0 stopped st₁ ov σu σs w z k j - z4Fac L b T0 stopped st₁ none σu σs w z k j) -
       (z4Fac L b T0 stopped st₀ ov σu σs w z k j - z4Fac L b T0 stopped st₀ none σu σs w z k j)‖ ≤
      ((M * C_sw2 + 2 * M * C_sw1 * C_q1) * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
        dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ)) := by
  intro stopped ov U_tail C_q1 U st₁ st₀
  have hUt1 : 1 ≤ U_tail := le_max_left _ _
  have hMU : M ≤ U_tail := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCq1_0 : 0 ≤ C_q1 := le_trans hCz7 (le_max_left _ _)
  have hov_dvd : L ∣ a.length := ⟨m, by rw [halen, mul_comm]⟩
  obtain ⟨_, _, hUer1, _⟩ := U_prod_bounds (n := n) (L := L) (k := k) hd hσ hσ1 hUt1
  have hsub_ball : ball (neut n L) (r_eff / 2) ⊆ ball (neut n L) r_eff := ball_subset_ball (by linarith)
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
  · have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
      rcases hreg with hlt | hrk
      · exact hreg_lt j hlt
      · rcases lt_or_eq_of_le hj_le with hlt | rfl
        · exact hreg_lt j hlt
        · exact hrk
    have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
    have hr_nb : NotBelowOv ov (z.take (j * L)) := fun a' pa' h ⟨h1, _⟩ => by
      dsimp only [ov] at h; cases h; exact hnot_ar h1
    have hr_ne : ∀ a' pa', ov = some (a', pa') → z.take (j * L) ≠ a' := fun a' pa' h heq => by
      dsimp only [ov] at h; cases h; exact hnot_ar (heq ▸ List.prefix_rfl)
    have hbp := blkFac_props (σ := σ) (U_tail := U_tail) (z := z) (k := k) (j := j)
      (σu := σu) (σs := σs) hM0 hMU hr hblkA hblkC
    have hb_a1 := (hball st₁ ov (Or.inr rfl) _ hr_reg hr_nb hr_ne).2
    have hb_a0 := (hball st₀ ov (Or.inr rfl) _ hr_reg hr_nb hr_ne).2
    have hb_n1 := (hball st₁ none (Or.inl rfl) _ hr_reg (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)).2
    have hb_n0 := (hball st₀ none (Or.inl rfl) _ hr_reg (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)).2
    have hmix := blk_mixed_diff_bound hM0 hbp.1 hbp.2.2.1 hbp.2.2.2
      (hsub_ball hb_a1) (hsub_ball hb_a0) (hsub_ball hb_n1) (hsub_ball hb_n0)
    have hABCD_eq :
        (z4Fac L b T0 stopped st₁ ov σu σs w z k j - z4Fac L b T0 stopped st₁ none σu σs w z k j) -
        (z4Fac L b T0 stopped st₀ ov σu σs w z k j - z4Fac L b T0 stopped st₀ none σu σs w z k j) =
        (blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) -
         blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st₁ none σs w (z.take (j * L) ++ s.1))) -
        (blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1)) -
         blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st₀ none σs w (z.take (j * L) ++ s.1))) := by
      rw [z4Fac_eq_blkFac hj_le hreg, z4Fac_eq_blkFac hj_le hreg,
        z4Fac_eq_blkFac hj_le hreg, z4Fac_eq_blkFac hj_le hreg]
    rw [hABCD_eq]
    by_cases hraq : z.take (j * L) <+: a ∧ z.take (j * L) <+: q
    · obtain ⟨hra, hrq⟩ := hraq
      have ha_ge : (z.take (j * L)).length + L ≤ a.length := by
        obtain ⟨⟨jr, hjr⟩, _, _, _, _⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl (z.take (j * L))
          .regular ((mem_regRootsT0_iff L b T0 _).1 ((isRegOf_stoppedFn_iff L b T0 W θ _).1 hr_reg).1)
        have hlt : (z.take (j * L)).length < a.length :=
          lt_of_le_of_ne hra.length_le (fun h => hnot_ar (hra.eq_of_length h ▸ List.prefix_rfl))
        rw [hjr, halen] at hlt ⊢
        have hjrm : jr < m := by nlinarith
        nlinarith
      obtain ⟨_, sv', hsv', hmn'⟩ := shortAt_prefix_mn_of_isReg hL hb hr_reg
      have hq_ge : (z.take (j * L)).length + L ≤ q.length := by
        have hq_eq : z.take (j * L) ++ q.drop (z.take (j * L)).length = q := by obtain ⟨t, rfl⟩ := hrq; simp
        have h1 := mn_le_length_of_mem_leaves sv' _ ((mem_leaves_of_sub hsv').1 (by rwa [hq_eq]))
        rw [List.length_drop] at h1; have := hrq.length_le; omega
      have hsh_m := shell_mixed_sw_sum_le hL hb hq_leaf halen hr_reg hnot_ar hsw2
      have hsh_s1 := shell_sw1_sum_le hd hL hσ hCsw1 halen hr_reg hnot_ar (hsw1 st₁)
      have hsh_s0 := shell_sw1_sum_le hd hL hσ hCsw1 halen hr_reg hnot_ar (hsw1 st₀)
      rw [if_pos hra] at hsh_s1 hsh_s0
      have hsh_q := (shell_q_sum_le (ov' := none) hd hL hb hσ hσ1 hr hr_le hCz7 hbal hq_leaf hr_reg
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun st' => hball st' none (Or.inl rfl) _ hr_reg (fun _ _ h => by cases h) (fun _ _ h => by cases h))
        (hZ7 none (Or.inl rfl))).1
      rw [if_pos hrq] at hsh_q
      have hpi_le : ∀ f : ShellIx n L → ℂ, ‖f‖ ≤ ∑ s : ShellIx n L, ‖f s‖ := fun f => by
        rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
        intro s; exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
      have hsub1 : dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (M * ∑ s : ShellIx n L,
          ‖(z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1) -
            z4f L b T0 stopped st₁ none σs w (z.take (j * L) ++ s.1)) -
           (z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1) -
            z4f L b T0 stopped st₀ none σs w (z.take (j * L) ++ s.1))‖) ≤
          (M * C_sw2 * ((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b)) *
            dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ)) := by
        by_cases hsame : a.take ((z.take (j * L)).length + L) = q.take ((z.take (j * L)).length + L)
        · rw [if_pos ⟨hra, hrq, hsame⟩] at hsh_m
          have hru : z.take (j * L) <+: a.take ((z.take (j * L)).length + L) := by
            conv_lhs =>
              rw [← prefix_take_eq hra, ← min_eq_left (Nat.le_add_right (z.take (j * L)).length L),
                ← List.take_take]
            exact List.take_prefix _ _
          have huq : a.take ((z.take (j * L)).length + L) <+: q := by
            rw [hsame]; exact List.take_prefix _ _
          have hule : unionLen [a, z, q] ≤
              (k * L + unionLenFrom (a.take ((z.take (j * L)).length + L)) [a, q]) + (3 * L + Blast L b) := by
            have h1 := unionLen_triple_perm_le_of_unionLenFrom hru (List.take_prefix (j * L) z)
              (List.take_prefix _ a) huq
            have hlen_u : (a.take ((z.take (j * L)).length + L)).length = (z.take (j * L)).length + L := by
              rw [List.length_take, min_eq_left ha_ge]
            omega
          have hsh_dp : dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
              dpow n ((1 - σ) * (unionLenFrom (a.take ((z.take (j * L)).length + L)) [a, q] : ℝ)) ≤
              ((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b) * dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ)) := by
            rw [← dpow_add, show (1 - σ) * ((k * L : ℕ) : ℝ) +
                (1 - σ) * (unionLenFrom (a.take ((z.take (j * L)).length + L)) [a, q] : ℝ) =
                (1 - σ) * ((k * L + unionLenFrom (a.take ((z.take (j * L)).length + L)) [a, q] : ℕ) : ℝ) by
                  push_cast; ring]
            exact dpow_shift_le (n := n) hd (α := 1 - σ) (by linarith) (by linarith) hule
          calc dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (M * _)
              ≤ dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (M * (C_sw2 * _)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsh_m hM0) (dpow_nonneg n _)
            _ = (M * C_sw2) * (dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * _) := by ring
            _ ≤ (M * C_sw2) * (((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b) * _) :=
                  mul_le_mul_of_nonneg_left hsh_dp (by positivity)
            _ = _ := by ring
        · rw [if_neg (by tauto)] at hsh_m
          have h0 : ∑ s : ShellIx n L, ‖(z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1) -
              z4f L b T0 stopped st₁ none σs w (z.take (j * L) ++ s.1)) -
              (z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1) -
              z4f L b T0 stopped st₀ none σs w (z.take (j * L) ++ s.1))‖ = 0 :=
            le_antisymm hsh_m (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          rw [h0, mul_zero, mul_zero]; exact mul_nonneg (by positivity) (dpow_nonneg n _)
      have hsub2 : dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (M *
          (‖(fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1)) -
            (fun s : ShellIx n L => z4f L b T0 stopped st₀ none σs w (z.take (j * L) ++ s.1))‖ +
           ‖(fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) -
            (fun s : ShellIx n L => z4f L b T0 stopped st₁ none σs w (z.take (j * L) ++ s.1))‖) *
          ‖(fun s : ShellIx n L => z4f L b T0 stopped st₁ none σs w (z.take (j * L) ++ s.1)) -
           (fun s : ShellIx n L => z4f L b T0 stopped st₀ none σs w (z.take (j * L) ++ s.1))‖) ≤
          (2 * M * C_sw1 * C_q1 * ((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b)) *
            dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ)) := by
        have hsum_xy : ‖(fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1)) -
              (fun s : ShellIx n L => z4f L b T0 stopped st₀ none σs w (z.take (j * L) ++ s.1))‖ +
            ‖(fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) -
              (fun s : ShellIx n L => z4f L b T0 stopped st₁ none σs w (z.take (j * L) ++ s.1))‖ ≤
            2 * C_sw1 * dpow n ((1 - σ) * ((a.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) := by
          have h0 := (hpi_le ((fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1)) -
              (fun s : ShellIx n L => z4f L b T0 stopped st₀ none σs w (z.take (j * L) ++ s.1)))).trans hsh_s0
          have h1 := (hpi_le ((fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) -
              (fun s : ShellIx n L => z4f L b T0 stopped st₁ none σs w (z.take (j * L) ++ s.1)))).trans hsh_s1
          linarith
        have hy_le := (hpi_le ((fun s : ShellIx n L => z4f L b T0 stopped st₁ none σs w (z.take (j * L) ++ s.1)) -
            (fun s : ShellIx n L => z4f L b T0 stopped st₀ none σs w (z.take (j * L) ++ s.1)))).trans hsh_q
        have hule : unionLen [a, z, q] ≤
            (k * L + (a.length - ((z.take (j * L)).length + L)) +
              (q.length - ((z.take (j * L)).length + L))) + (3 * L + Blast L b) := by
          have h1 := unionLen_triple_perm_le (List.take_prefix (j * L) z) hrq
            (List.take_prefix (j * L) z) hra
          omega
        have hprod_dp : dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
            (dpow n ((1 - σ) * ((a.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) *
              dpow n ((1 - σ) * ((q.length - ((z.take (j * L)).length + L) : ℕ) : ℝ))) ≤
            ((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b) * dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ)) := by
          rw [← mul_assoc, ← dpow_add, ← dpow_add,
            show (1 - σ) * ((k * L : ℕ) : ℝ) +
                (1 - σ) * ((a.length - ((z.take (j * L)).length + L) : ℕ) : ℝ) +
                (1 - σ) * ((q.length - ((z.take (j * L)).length + L) : ℕ) : ℝ) =
                (1 - σ) * ((k * L + (a.length - ((z.take (j * L)).length + L)) +
                  (q.length - ((z.take (j * L)).length + L)) : ℕ) : ℝ) by push_cast; ring]
          exact dpow_shift_le (n := n) hd (α := 1 - σ) (by linarith) (by linarith) hule
        calc dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (M * (‖_‖ + ‖_‖) * ‖_‖)
            ≤ dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (M * (2 * C_sw1 * _) * (C_q1 * _)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hsum_xy hM0)
                  hy_le (norm_nonneg _) (mul_nonneg hM0 (mul_nonneg (by positivity) (dpow_nonneg n _)))) (dpow_nonneg n _)
          _ = (2 * M * C_sw1 * C_q1) * (dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (_ * _)) := by ring
          _ ≤ (2 * M * C_sw1 * C_q1) * (((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b) * _) :=
                mul_le_mul_of_nonneg_left hprod_dp (by positivity)
          _ = _ := by ring
      have hpow_eq : ((n + 1 : ℕ) : ℝ) ^ L * ((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b) =
          ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b) := by rw [← pow_add]; congr 1; omega
      calc _ ≤ (((n + 1 : ℕ) : ℝ) ^ L * U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ))) * _ :=
            mul_le_mul_of_nonneg_right (hUer1 j hj) (norm_nonneg _)
        _ ≤ (((n + 1 : ℕ) : ℝ) ^ L * U_tail) *
              (dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
                (M * ∑ s : ShellIx n L, _ + M * (‖_‖ + ‖_‖) * ‖_‖)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmix (dpow_nonneg n _)) (by positivity)
        _ = (((n + 1 : ℕ) : ℝ) ^ L * U_tail) *
              (dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (M * ∑ s : ShellIx n L, _) +
               dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * (M * (‖_‖ + ‖_‖) * ‖_‖)) := by rw [mul_add]
        _ ≤ (((n + 1 : ℕ) : ℝ) ^ L * U_tail) *
              ((M * C_sw2 * ((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b)) * _ +
               (2 * M * C_sw1 * C_q1 * ((n + 1 : ℕ) : ℝ) ^ (3 * L + Blast L b)) * _) :=
            mul_le_mul_of_nonneg_left (add_le_add hsub1 hsub2) (by positivity)
        _ = ((M * C_sw2 + 2 * M * C_sw1 * C_q1) * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
              dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ)) := by rw [← hpow_eq]; ring
    · have hzero : (blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) -
          blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st₁ none σs w (z.take (j * L) ++ s.1))) -
          (blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1)) -
          blkFac L σu σs z k j (fun s : ShellIx n L => z4f L b T0 stopped st₀ none σs w (z.take (j * L) ++ s.1))) = 0 := by
        by_cases hra : z.take (j * L) <+: a
        · have hrq : ¬ (z.take (j * L) <+: q) := fun h => hraq ⟨hra, h⟩
          have hf1 : (fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) =
              (fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1)) :=
            funext fun s => (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := ov)
              hr_reg s.2 hr_nb hr_ne (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hov_dvd)
              (fun h => hrq ((List.prefix_append _ _).trans h))).1
          have hf2 : (fun s : ShellIx n L => z4f L b T0 stopped st₁ none σs w (z.take (j * L) ++ s.1)) =
              (fun s : ShellIx n L => z4f L b T0 stopped st₀ none σs w (z.take (j * L) ++ s.1)) :=
            funext fun s => (z4f_update_eq_of_not_prefix hL hb (st := st) (σs := σs) (w := w) (ov := none)
              hr_reg s.2 (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
              (fun h => hrq ((List.prefix_append _ _).trans h))).1
          rw [hf1, hf2, sub_self]
        · have hsh1 := shell_sw1_sum_le hd hL hσ hCsw1 halen hr_reg hnot_ar (hsw1 st₁)
          have hsh0 := shell_sw1_sum_le hd hL hσ hCsw1 halen hr_reg hnot_ar (hsw1 st₀)
          rw [if_neg hra] at hsh1 hsh0
          have heq1 : (fun s : ShellIx n L => z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1)) =
              (fun s : ShellIx n L => z4f L b T0 stopped st₁ none σs w (z.take (j * L) ++ s.1)) := by
            funext s
            have hs0 : ‖z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s.1) -
                z4f L b T0 stopped st₁ none σs w (z.take (j * L) ++ s.1)‖ = 0 :=
              le_antisymm ((Finset.single_le_sum
                (f := fun s' : ShellIx n L => ‖z4f L b T0 stopped st₁ ov σs w (z.take (j * L) ++ s'.1) -
                  z4f L b T0 stopped st₁ none σs w (z.take (j * L) ++ s'.1)‖)
                (fun _ _ => norm_nonneg _) (Finset.mem_univ s)).trans hsh1) (norm_nonneg _)
            exact sub_eq_zero.mp (norm_eq_zero.mp hs0)
          have heq0 : (fun s : ShellIx n L => z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1)) =
              (fun s : ShellIx n L => z4f L b T0 stopped st₀ none σs w (z.take (j * L) ++ s.1)) := by
            funext s
            have hs0 : ‖z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s.1) -
                z4f L b T0 stopped st₀ none σs w (z.take (j * L) ++ s.1)‖ = 0 :=
              le_antisymm ((Finset.single_le_sum
                (f := fun s' : ShellIx n L => ‖z4f L b T0 stopped st₀ ov σs w (z.take (j * L) ++ s'.1) -
                  z4f L b T0 stopped st₀ none σs w (z.take (j * L) ++ s'.1)‖)
                (fun _ _ => norm_nonneg _) (Finset.mem_univ s)).trans hsh0) (norm_nonneg _)
            exact sub_eq_zero.mp (norm_eq_zero.mp hs0)
          rw [heq1, heq0, sub_self, sub_self, sub_self]
      rw [hzero, norm_zero, mul_zero]; exact mul_nonneg (by positivity) (dpow_nonneg n _)
  · push Not at hreg
    have hjk : j = k := by omega
    have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
    obtain ⟨hAB, hAC, hAD⟩ := hlC_all_eq hnr
    rw [hjk, hAC, ← hAB, hAD, sub_self, sub_self, sub_self, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (dpow_nonneg n _)

/-- Case `(c)` bound (6): `‖∇_q (z4C ov - z4C none)‖ ≤ C₆ d^{-(1-ε)|[a,z,q]|}` (`¬ (a <+: z)`). -/
private lemma caseC_bound6 (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {ε σ r_eff M M_last C_z7 C_sw1 C_sw2 C_abs1 C_abs2 : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hσ1 : σ < 1) (hσε : σ < ε)
    (hr : 0 < r_eff) (hr_le : r_eff ≤ 2) (hM0 : 0 ≤ M) (hMl0 : 0 ≤ M_last)
    (hCz7 : 0 ≤ C_z7) (hCsw1 : 0 ≤ C_sw1) (hCsw2 : 0 ≤ C_sw2) (hCabs1 : 0 ≤ C_abs1) (hCabs2 : 0 ≤ C_abs2)
    (habs1 : ∀ m : ℕ, (1 + (m : ℝ)) ^ 1 * dpow n ((1 - σ) * (m : ℝ)) ≤ C_abs1 * dpow n ((1 - ε) * (m : ℝ)))
    (habs2 : ∀ m : ℕ, (1 + (m : ℝ)) ^ 2 * dpow n ((1 - σ) * (m : ℝ)) ≤ C_abs2 * dpow n ((1 - ε) * (m : ℝ)))
    (hlC_bdd : ∀ s : PTree n, s.mx ≤ Blast L b → ∀ (σs : Pos n → Bool) (γ : Pos n),
      γ ∈ nodes s → |lastC s σs γ| ≤ M_last)
    (hblkA : ∀ (τ : Pos n → Bool) (s : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) (ball (neut n L) r_eff) ∧
      (∀ x ∈ ball (neut n L) r_eff, ‖blkA (𝕜 := ℂ) L (extV x) τ s‖ ≤ dpow n ((1 - σ) * (L : ℝ))) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) x‖ ≤ M)
    (hblkC : ∀ (τ : Pos n → Bool) (γ : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) (ball (neut n L) r_eff) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τ γ) x‖ ≤ M)
    {T0 : PTree n} (hbal : Balanced 4 T0) {W θ : Pos n → ℝ} {st σs : Pos n → Bool} {σu : Bool}
    {a q z : Pos n} {w : ℂ} {m : ℕ}
    (hq_leaf : q ∈ leaves (shortAt b T0 (stoppedFn L b T0 W θ)))
    (hroot : isRegOf L b T0 (stoppedFn L b T0 W θ) [] = true)
    (halen : a.length = m * L) (hnot_az : ¬ (a <+: z))
    (hball : ∀ st' : Pos n → Bool, ∀ ov' : Option (Pos n × ℝ), (ov' = none ∨ ov' = some (a, pN n)) →
      ∀ v : Pos n, isRegOf L b T0 (stoppedFn L b T0 W θ) v = true →
        NotBelowOv ov' v → (∀ a' pa', ov' = some (a', pa') → v ≠ a') →
        (fun s : ShellIx n L => (tf (promAt T0 st') σs ov' (v ++ s.1) : ℂ)) ∈ ball (neut n L) (r_eff / 2) ∧
        (fun s : ShellIx n L => z4f L b T0 (stoppedFn L b T0 W θ) st' ov' σs w (v ++ s.1)) ∈
          ball (neut n L) (r_eff / 2))
    (hZ7 : ∀ ov' : Option (Pos n × ℝ), (ov' = none ∨ ov' = some (a, pN n)) →
      ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv ov' u → u <+: q →
        ‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0 W θ) st' ov' σs w u) st q‖ +
          ‖nablaQ (fun st' => (tf (promAt T0 st') σs ov' u : ℂ)) st q‖ ≤
            C_z7 * dpow n ((1 - σ) * (unionLenFrom u [q] : ℝ)))
    (hsw1 : ∀ st' : Pos n → Bool, ∀ j ≤ m,
      ‖z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w (a.take (j * L)) -
          z4f L b T0 (stoppedFn L b T0 W θ) st' none σs w (a.take (j * L))‖ ≤
        C_sw1 * dpow n ((1 - 3 * σ / 8) * (((m - j) * L : ℕ) : ℝ)))
    (hsw2 : ∀ j ≤ m, a.take (j * L) <+: q →
      ‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0 W θ) st' (some (a, pN n)) σs w (a.take (j * L)) -
          z4f L b T0 (stoppedFn L b T0 W θ) st' none σs w (a.take (j * L))) st q‖ ≤
        C_sw2 * dpow n ((1 - σ) * (unionLenFrom (a.take (j * L)) [a, q] : ℝ))) :
    let stopped := stoppedFn L b T0 W θ
    let ov := some (a, pN n)
    let U_tail := max 1 (max M M_last)
    let C_q1 := max C_z7 (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b))
    let C3 := M * C_sw1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * C_abs1
    let C6_main := ((M * C_sw2 + 2 * M * C_sw1 * C_q1 + 2 * M * M * C_sw1 * C_q1) * U_tail *
      ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) * C_abs2
    let C6 := max (2 * C3 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) C6_main
    ‖nablaQ (fun st' => z4C L b T0 stopped st' ov σu σs w z -
        z4C L b T0 stopped st' none σu σs w z) st q‖ ≤
      C6 * dpow n ((1 - ε) * (unionLen [a, z, q] : ℝ)) := by
  intro stopped ov U_tail C_q1 C3 C6_main C6
  have hUt1 : 1 ≤ U_tail := le_max_left _ _
  have hMU : M ≤ U_tail := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMlU : M_last ≤ U_tail := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCq1_0 : 0 ≤ C_q1 := le_trans hCz7 (le_max_left _ _)
  have hC3_0 : 0 ≤ C3 := by positivity
  have hC6_0 : 0 ≤ C6 := le_trans (by positivity) (le_max_left _ _)
  have hov_dvd : L ∣ a.length := ⟨m, by rw [halen, mul_comm]⟩
  let k := blkSteps L (isRegOf L b T0 stopped) z
  obtain ⟨hkL, hreg_lt, hterm⟩ := blkSteps_spec hL (isRegOf L b T0 stopped) z
  have hk_def : k = blkSteps L (isRegOf L b T0 stopped) z := rfl
  rw [← hk_def] at hkL hreg_lt hterm
  let st₁ := Function.update st q true
  let st₀ := Function.update st q false
  by_cases hlastq : isRegOf L b T0 stopped (z.take (k * L)) = false ∧ z.take (k * L) <+: q
  · obtain ⟨hnr_k, hrkq⟩ := hlastq
    have hk1 : 1 ≤ k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.zero_mul, List.take_zero, hroot] at hnr_k; cases hnr_k
    obtain ⟨⟨su, hsu, hmx⟩, _⟩ := last_piece_sub_le_Blast hL hb hbal hk1 hkL (hreg_lt (k - 1) (by omega)) hnr_k
    have hq_eq : z.take (k * L) ++ q.drop (z.take (k * L)).length = q := by obtain ⟨t, rfl⟩ := hrkq; simp
    have hq_len_le : q.length - (z.take (k * L)).length ≤ Blast L b := by
      have := length_le_mx_of_mem_leaves ((mem_leaves_of_sub hsu).1 (by rwa [hq_eq]))
      rw [List.length_drop] at this; omega
    have hb1 := caseC_bound3 (σu := σu) hd hL hb hε hε1 hσ hσ1 hσε hr hM0 hMl0 hCsw1 hCabs1 habs1
      hlC_bdd hblkA hblkC hbal hroot halen hnot_az
      (fun ov' hov' v hv hnb hne => (hball st₁ ov' hov' v hv hnb hne).2) (hsw1 st₁)
    have hb0 := caseC_bound3 (σu := σu) hd hL hb hε hε1 hσ hσ1 hσε hr hM0 hMl0 hCsw1 hCabs1 habs1
      hlC_bdd hblkA hblkC hbal hroot halen hnot_az
      (fun ov' hov' v hv hnb hne => (hball st₀ ov' hov' v hv hnb hne).2) (hsw1 st₀)
    have hule : unionLen [a, z, q] ≤ unionLen [a, z] + Blast L b := by
      have := unionLen_switch_last_piece (List.take_prefix (k * L) z) hrkq (a := a); omega
    have hshift := dpow_shift_le (n := n) hd (α := 1 - ε) (by linarith) (by linarith) hule
    have hC_le : 2 * C3 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b) ≤ C6 := le_max_left _ _
    calc ‖nablaQ (fun st' => z4C L b T0 stopped st' ov σu σs w z -
            z4C L b T0 stopped st' none σu σs w z) st q‖
        ≤ _ := norm_sub_le _ _
      _ ≤ (2 * C3) * dpow n ((1 - ε) * (unionLen [a, z] : ℝ)) := by linarith
      _ ≤ (2 * C3) * (((n + 1 : ℕ) : ℝ) ^ (Blast L b) * dpow n ((1 - ε) * (unionLen [a, z, q] : ℝ))) :=
            mul_le_mul_of_nonneg_left hshift (by positivity)
      _ = (2 * C3 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) * dpow n ((1 - ε) * (unionLen [a, z, q] : ℝ)) := by ring
      _ ≤ C6 * dpow n ((1 - ε) * (unionLen [a, z, q] : ℝ)) := mul_le_mul_of_nonneg_right hC_le (dpow_nonneg n _)
  · have hnotq : isRegOf L b T0 stopped (z.take (k * L)) = false → ¬ (z.take (k * L) <+: q) :=
      fun h1 h2 => hlastq ⟨h1, h2⟩
    obtain ⟨hnodes_u, hsub_u⟩ := mem_nodes_actT_update_iff (st := st) hL hb hroot hnotq
    rw [← hk_def] at hsub_u
    by_cases hz : z ∈ nodes (actT b T0 stopped st₁)
    · have hz0 : z ∈ nodes (actT b T0 stopped st₀) := hnodes_u.1 hz
      obtain ⟨hz_len, hlC_le1⟩ := z_length_and_lC_le (σu := σu) (σs := σs) hL hb hMl0 hlC_bdd hbal hroot hz
      obtain ⟨_, hlC_le0⟩ := z_length_and_lC_le (σu := σu) (σs := σs) hL hb hMl0 hlC_bdd hbal hroot hz0
      rw [← hk_def] at hz_len hlC_le1 hlC_le0
      dsimp only [nablaQ]
      rw [z4C_eq_prod_fac hL hz (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hnot_az),
        z4C_eq_prod_fac hL hz (ov := none) (fun _ _ h => by cases h),
        z4C_eq_prod_fac hL hz0 (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hnot_az),
        z4C_eq_prod_fac hL hz0 (ov := none) (fun _ _ h => by cases h)]
      let U : ℕ → ℝ := fun j => if j < k then dpow n ((1 - σ) * (L : ℝ)) else U_tail
      obtain ⟨hU0, _, hUer1, hUer2⟩ := U_prod_bounds (n := n) (L := L) (k := k) hd hσ hσ1 hUt1
      have hsub_ball : ball (neut n L) (r_eff / 2) ⊆ ball (neut n L) r_eff := ball_subset_ball (by linarith)
      let A := z4Fac L b T0 stopped st₁ ov σu σs w z k
      let B := z4Fac L b T0 stopped st₀ ov σu σs w z k
      let C := z4Fac L b T0 stopped st₁ none σu σs w z k
      let D := z4Fac L b T0 stopped st₀ none σu σs w z k
      have hlC_all_eq : isRegOf L b T0 stopped (z.take (k * L)) = false →
          A k = B k ∧ A k = C k ∧ A k = D k := fun hnr => by
        have hs1 := hsub_u hnr
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [A, B, z4Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr]), if_neg (lt_irrefl k), if_neg (by simp [hnr])]
          congr 1; unfold lC; rw [hs1]
        · dsimp only [A, C, z4Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr]), if_neg (lt_irrefl k), if_neg (by simp [hnr])]
        · dsimp only [A, D, z4Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr]), if_neg (lt_irrefl k), if_neg (by simp [hnr])]
          congr 1; unfold lC; rw [hs1]
      have hfac_le : ∀ (st' : Pos n → Bool) (ov' : Option (Pos n × ℝ)), (ov' = none ∨ ov' = ov) →
          (isRegOf L b T0 stopped (z.take (k * L)) = false →
            ‖(lC (actT b T0 stopped st') σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ)‖ ≤ M_last) →
          ∀ j < k + 1, ‖z4Fac L b T0 stopped st' ov' σu σs w z k j‖ ≤ U j := by
        intro st' ov' hov' hlC' j hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj
        by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
        · rw [z4Fac_eq_blkFac hj_le hreg]
          have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
            rcases hreg with hlt | hrk
            · exact hreg_lt j hlt
            · rcases lt_or_eq_of_le hj_le with hlt | rfl
              · exact hreg_lt j hlt
              · exact hrk
          have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
          have hnb : NotBelowOv ov' (z.take (j * L)) := fun a' pa' h ⟨h1, _⟩ => by
            rcases hov' with rfl | rfl
            · cases h
            · dsimp only [ov] at h; cases h; exact hnot_ar h1
          have hne : ∀ a' pa', ov' = some (a', pa') → z.take (j * L) ≠ a' := fun a' pa' h heq => by
            rcases hov' with rfl | rfl
            · cases h
            · dsimp only [ov] at h; cases h; exact hnot_ar (heq ▸ List.prefix_rfl)
          exact (blkFac_props hM0 hMU hr hblkA hblkC).2.1 _ (hsub_ball (hball st' ov' hov' _ hr_reg hnb hne).2)
        · push Not at hreg
          have hjk : j = k := by omega
          have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
          rw [hjk]
          have h1 : z4Fac L b T0 stopped st' ov' σu σs w z k k =
              (lC (actT b T0 stopped st') σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ) := by
            dsimp only [z4Fac]; rw [if_neg (lt_irrefl k), if_neg (by simp [hnr])]
          rw [h1, show U k = U_tail by simp [U]]; exact (hlC' hnr).trans hMlU
      have hAC_BD_j : ∀ j < k + 1,
          ‖A j - C j‖ ≤ (if z.take (j * L) <+: a then
            (M * C_sw1) * dpow n ((1 - σ) * ((a.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) else 0) ∧
          ‖B j - D j‖ ≤ (if z.take (j * L) <+: a then
            (M * C_sw1) * dpow n ((1 - σ) * ((a.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) else 0) := by
        intro j hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj
        by_cases hreg : j < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
        · have hr_reg : isRegOf L b T0 stopped (z.take (j * L)) = true := by
            rcases hreg with hlt | hrk
            · exact hreg_lt j hlt
            · rcases lt_or_eq_of_le hj_le with hlt | rfl
              · exact hreg_lt j hlt
              · exact hrk
          have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
          have hbp := blkFac_props (σ := σ) (U_tail := U_tail) (z := z) (k := k) (j := j)
            (σu := σu) (σs := σs) hM0 hMU hr hblkA hblkC
          have hstep : ∀ st' : Pos n → Bool,
              ‖z4Fac L b T0 stopped st' ov σu σs w z k j - z4Fac L b T0 stopped st' none σu σs w z k j‖ ≤
                if z.take (j * L) <+: a then
                  (M * C_sw1) * dpow n ((1 - σ) * ((a.length - ((z.take (j * L)).length + L) : ℕ) : ℝ))
                else 0 := by
            intro st'
            rw [z4Fac_eq_blkFac hj_le hreg, z4Fac_eq_blkFac hj_le hreg]
            have hb_ov := (hball st' ov (Or.inr rfl) _ hr_reg
              (fun a' pa' h ⟨h1, _⟩ => by dsimp only [ov] at h; cases h; exact hnot_ar h1)
              (fun a' pa' h heq => by dsimp only [ov] at h; cases h; exact hnot_ar (heq ▸ List.prefix_rfl))).2
            have hb_none := (hball st' none (Or.inl rfl) _ hr_reg
              (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)).2
            have hc1 := c1_diff_bound hbp.1 hbp.2.2.1 (hsub_ball hb_ov) (hsub_ball hb_none)
            have hpi : ‖(fun s : ShellIx n L => z4f L b T0 stopped st' ov σs w (z.take (j * L) ++ s.1)) -
                (fun s : ShellIx n L => z4f L b T0 stopped st' none σs w (z.take (j * L) ++ s.1))‖ ≤
                ∑ s : ShellIx n L, ‖z4f L b T0 stopped st' ov σs w (z.take (j * L) ++ s.1) -
                  z4f L b T0 stopped st' none σs w (z.take (j * L) ++ s.1)‖ := by
              rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
              intro s; exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
            have hsh := shell_sw1_sum_le hd hL hσ hCsw1 halen hr_reg hnot_ar (hsw1 st')
            split_ifs at hsh ⊢
            · calc _ ≤ M * _ := hc1
                _ ≤ M * _ := mul_le_mul_of_nonneg_left hpi hM0
                _ ≤ M * (C_sw1 * _) := mul_le_mul_of_nonneg_left hsh hM0
                _ = (M * C_sw1) * _ := by ring
            · exact hc1.trans ((mul_le_mul_of_nonneg_left (hpi.trans hsh) hM0).trans (by simp))
          exact ⟨hstep st₁, hstep st₀⟩
        · push Not at hreg
          have hjk : j = k := by omega
          have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
          obtain ⟨hAB, hAC, hAD⟩ := hlC_all_eq hnr
          rw [hjk]
          have h0 : 0 ≤ if z.take (k * L) <+: a then
              (M * C_sw1) * dpow n ((1 - σ) * ((a.length - ((z.take (k * L)).length + L) : ℕ) : ℝ)) else 0 := by
            split_ifs
            · exact mul_nonneg (by positivity) (dpow_nonneg n _)
            · exact le_rfl
          exact ⟨by rw [hAC, sub_self, norm_zero]; exact h0,
            by rw [← hAB, hAD, sub_self, norm_zero]; exact h0⟩
      have hAB_CD_l : ∀ l < k + 1,
          ‖A l - B l‖ ≤ (if z.take (l * L) <+: q then
            (M * C_q1) * dpow n ((1 - σ) * ((q.length - ((z.take (l * L)).length + L) : ℕ) : ℝ)) else 0) ∧
          ‖C l - D l‖ ≤ (if z.take (l * L) <+: q then
            (M * C_q1) * dpow n ((1 - σ) * ((q.length - ((z.take (l * L)).length + L) : ℕ) : ℝ)) else 0) := by
        intro l hl
        have hl_le : l ≤ k := Nat.lt_succ_iff.mp hl
        by_cases hreg : l < k ∨ isRegOf L b T0 stopped (z.take (k * L)) = true
        · have hr_reg : isRegOf L b T0 stopped (z.take (l * L)) = true := by
            rcases hreg with hlt | hrk
            · exact hreg_lt l hlt
            · rcases lt_or_eq_of_le hl_le with hlt | rfl
              · exact hreg_lt l hlt
              · exact hrk
          have hnot_ar : ¬ (a <+: z.take (l * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
          have hbp := blkFac_props (σ := σ) (U_tail := U_tail) (z := z) (k := k) (j := l)
            (σu := σu) (σs := σs) hM0 hMU hr hblkA hblkC
          have hstep : ∀ ov' : Option (Pos n × ℝ), (ov' = none ∨ ov' = ov) →
              ‖z4Fac L b T0 stopped st₁ ov' σu σs w z k l - z4Fac L b T0 stopped st₀ ov' σu σs w z k l‖ ≤
                if z.take (l * L) <+: q then
                  (M * C_q1) * dpow n ((1 - σ) * ((q.length - ((z.take (l * L)).length + L) : ℕ) : ℝ))
                else 0 := by
            intro ov' hov'
            rw [z4Fac_eq_blkFac hl_le hreg, z4Fac_eq_blkFac hl_le hreg]
            have hnb : NotBelowOv ov' (z.take (l * L)) := fun a' pa' h ⟨h1, _⟩ => by
              rcases hov' with rfl | rfl
              · cases h
              · dsimp only [ov] at h; cases h; exact hnot_ar h1
            have hne : ∀ a' pa', ov' = some (a', pa') → z.take (l * L) ≠ a' := fun a' pa' h heq => by
              rcases hov' with rfl | rfl
              · cases h
              · dsimp only [ov] at h; cases h; exact hnot_ar (heq ▸ List.prefix_rfl)
            have hdvd : ∀ a' pa', ov' = some (a', pa') → L ∣ a'.length := fun a' pa' h => by
              rcases hov' with rfl | rfl
              · cases h
              · dsimp only [ov] at h; cases h; exact hov_dvd
            have hc1 := c1_diff_bound hbp.1 hbp.2.2.1
              (hsub_ball (hball st₁ ov' hov' _ hr_reg hnb hne).2)
              (hsub_ball (hball st₀ ov' hov' _ hr_reg hnb hne).2)
            have hpi : ‖(fun s : ShellIx n L => z4f L b T0 stopped st₁ ov' σs w (z.take (l * L) ++ s.1)) -
                (fun s : ShellIx n L => z4f L b T0 stopped st₀ ov' σs w (z.take (l * L) ++ s.1))‖ ≤
                ∑ s : ShellIx n L, ‖z4f L b T0 stopped st₁ ov' σs w (z.take (l * L) ++ s.1) -
                  z4f L b T0 stopped st₀ ov' σs w (z.take (l * L) ++ s.1)‖ := by
              rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
              intro s; exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
            have hsh := (shell_q_sum_le hd hL hb hσ hσ1 hr hr_le hCz7 hbal hq_leaf hr_reg hnb hne hdvd
              (fun st' => hball st' ov' hov' _ hr_reg hnb hne) (hZ7 ov' hov')).1
            split_ifs at hsh ⊢
            · calc _ ≤ M * _ := hc1
                _ ≤ M * _ := mul_le_mul_of_nonneg_left hpi hM0
                _ ≤ M * (C_q1 * _) := mul_le_mul_of_nonneg_left hsh hM0
                _ = (M * C_q1) * _ := by ring
            · exact hc1.trans ((mul_le_mul_of_nonneg_left (hpi.trans hsh) hM0).trans (by simp))
          exact ⟨hstep ov (Or.inr rfl), hstep none (Or.inl rfl)⟩
        · push Not at hreg
          have hlk : l = k := by omega
          have hnr : isRegOf L b T0 stopped (z.take (k * L)) = false := Bool.eq_false_iff.mpr hreg.2
          obtain ⟨hAB, hAC, hAD⟩ := hlC_all_eq hnr
          rw [hlk]
          have h0 : 0 ≤ if z.take (k * L) <+: q then
              (M * C_q1) * dpow n ((1 - σ) * ((q.length - ((z.take (k * L)).length + L) : ℕ) : ℝ)) else 0 := by
            split_ifs
            · exact mul_nonneg (by positivity) (dpow_nonneg n _)
            · exact le_rfl
          exact ⟨by rw [hAB, sub_self, norm_zero]; exact h0,
            by rw [← hAC, hAD, sub_self, norm_zero]; exact h0⟩
      -- Single-sum bound for `j ∈ range (k + 1)`
      have hsingle_j : ∀ j ∈ range (k + 1),
          (∏ i ∈ (range (k + 1)).erase j, U i) * ‖(A j - C j) - (B j - D j)‖ ≤
            ((M * C_sw2 + 2 * M * C_sw1 * C_q1) * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
              dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ)) :=
        fun j hj => caseC_bound6_single (M_last := M_last) (σu := σu) hd hL hb hσ hσ1 hr hr_le
          hM0 hCz7 hCsw1 hCsw2 hblkA hblkC hbal hq_leaf halen hnot_az hreg_lt hz_len
          hball hZ7 hsw1 hsw2 hlC_all_eq hj
      -- Double-sum bound
      have hdouble_jl : ∀ j ∈ range (k + 1), ∀ l ∈ (range (k + 1)).erase j,
          (∏ i ∈ ((range (k + 1)).erase j).erase l, U i) *
            (‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖) ≤
          (2 * M * M * C_sw1 * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
            dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ)) := by
        intro j hj l hl
        have hj_lt : j < k + 1 := Finset.mem_range.mp hj
        have hl_lt : l < k + 1 := Finset.mem_range.mp (Finset.mem_of_mem_erase hl)
        obtain ⟨hAC, hBD⟩ := hAC_BD_j j hj_lt
        obtain ⟨hAB, hCD⟩ := hAB_CD_l l hl_lt
        by_cases hcond : z.take (j * L) <+: a ∧ z.take (l * L) <+: q
        · obtain ⟨hja, hlq⟩ := hcond
          rw [if_pos hja] at hAC hBD
          rw [if_pos hlq] at hAB hCD
          have hja_ge : (z.take (j * L)).length + L ≤ a.length := by
            have hnot_ar : ¬ (a <+: z.take (j * L)) := fun h => hnot_az (h.trans (List.take_prefix _ _))
            have hlt : (z.take (j * L)).length < a.length :=
              lt_of_le_of_ne hja.length_le (fun h => hnot_ar (hja.eq_of_length h ▸ List.prefix_rfl))
            have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj_lt
            have hlen_j : (z.take (j * L)).length = j * L := by
              rw [List.length_take, min_eq_left (le_trans (Nat.mul_le_mul_right L hj_le) hkL)]
            rw [hlen_j, halen] at hlt ⊢
            have hjm : j < m := by nlinarith
            nlinarith
          have hlq_ge : (z.take (l * L)).length + L ≤ q.length := by
            have hl_le : l ≤ k := Nat.lt_succ_iff.mp hl_lt
            by_cases hrl : isRegOf L b T0 stopped (z.take (l * L)) = true
            · obtain ⟨_, sv', hsv', hmn'⟩ := shortAt_prefix_mn_of_isReg hL hb hrl
              have hq_eq : z.take (l * L) ++ q.drop (z.take (l * L)).length = q := by obtain ⟨t, rfl⟩ := hlq; simp
              have h1 := mn_le_length_of_mem_leaves sv' _ ((mem_leaves_of_sub hsv').1 (by rwa [hq_eq]))
              rw [List.length_drop] at h1; have := hlq.length_le; omega
            · exfalso
              rcases lt_or_eq_of_le hl_le with hlt | rfl
              · exact hrl (hreg_lt l hlt)
              · exact hnotq (Bool.eq_false_iff.mpr hrl) hlq
          have hule : unionLen [a, z, q] ≤
              (k * L + (a.length - ((z.take (j * L)).length + L)) +
                (q.length - ((z.take (l * L)).length + L))) + (2 * L + Blast L b) := by
            have h1 := unionLen_triple_perm_le (List.take_prefix (l * L) z) hlq
              (List.take_prefix (j * L) z) hja
            omega
          have hprod_dp : dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) *
              (dpow n ((1 - σ) * ((a.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) *
                dpow n ((1 - σ) * ((q.length - ((z.take (l * L)).length + L) : ℕ) : ℝ))) ≤
              ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ)) := by
            rw [← mul_assoc, ← dpow_add, ← dpow_add,
              show (1 - σ) * ((k * L : ℕ) : ℝ) +
                  (1 - σ) * ((a.length - ((z.take (j * L)).length + L) : ℕ) : ℝ) +
                  (1 - σ) * ((q.length - ((z.take (l * L)).length + L) : ℕ) : ℝ) =
                  (1 - σ) * ((k * L + (a.length - ((z.take (j * L)).length + L)) +
                    (q.length - ((z.take (l * L)).length + L)) : ℕ) : ℝ) by push_cast; ring]
            exact dpow_shift_le (n := n) hd (α := 1 - σ) (by linarith) (by linarith) hule
          have hpow_eq : ((n + 1 : ℕ) : ℝ) ^ (2 * L) * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) =
              ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b) := by rw [← pow_add]; congr 1; omega
          have hpair : ‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖ ≤
              (2 * M * M * C_sw1 * C_q1) *
                (dpow n ((1 - σ) * ((a.length - ((z.take (j * L)).length + L) : ℕ) : ℝ)) *
                  dpow n ((1 - σ) * ((q.length - ((z.take (l * L)).length + L) : ℕ) : ℝ))) := by
            have h1 := mul_le_mul hAC hCD (norm_nonneg _) (mul_nonneg (by positivity) (dpow_nonneg n _))
            have h2 := mul_le_mul hAB hBD (norm_nonneg _) (mul_nonneg (by positivity) (dpow_nonneg n _))
            linarith
          calc _ ≤ (((n + 1 : ℕ) : ℝ) ^ (2 * L) * U_tail * dpow n ((1 - σ) * ((k * L : ℕ) : ℝ))) *
                ((2 * M * M * C_sw1 * C_q1) * _) :=
                mul_le_mul (hUer2 j hj l hl) hpair (by positivity) (mul_nonneg (by positivity) (dpow_nonneg n _))
            _ = (2 * M * M * C_sw1 * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L)) *
                (dpow n ((1 - σ) * ((k * L : ℕ) : ℝ)) * _) := by ring
            _ ≤ (2 * M * M * C_sw1 * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L)) *
                (((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * _) :=
                mul_le_mul_of_nonneg_left hprod_dp (by positivity)
            _ = (2 * M * M * C_sw1 * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
                dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ)) := by rw [← hpow_eq]; ring
        · have hzero : ‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖ = 0 := by
            by_cases hja : z.take (j * L) <+: a
            · have hlq : ¬ (z.take (l * L) <+: q) := fun h => hcond ⟨hja, h⟩
              rw [if_neg hlq] at hAB hCD
              rw [le_antisymm hAB (norm_nonneg _), le_antisymm hCD (norm_nonneg _)]; ring
            · rw [if_neg hja] at hAC hBD
              rw [le_antisymm hAC (norm_nonneg _), le_antisymm hBD (norm_nonneg _)]; ring
          rw [hzero, mul_zero]; exact mul_nonneg (by positivity) (dpow_nonneg n _)
      -- Assemble via `prod_mixed_diff_bound` + `habs2`
      have htel := prod_mixed_diff_bound (k + 1) A B C D U hU0
        (hfac_le st₁ ov (Or.inr rfl) hlC_le1) (hfac_le st₀ ov (Or.inr rfl) hlC_le0)
        (hfac_le st₁ none (Or.inl rfl) hlC_le1) (hfac_le st₀ none (Or.inl rfl) hlC_le0)
      have hs1 := Finset.sum_le_sum hsingle_j
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs1
      have hs2 : ∑ j ∈ range (k + 1), ∑ l ∈ (range (k + 1)).erase j,
          (∏ i ∈ ((range (k + 1)).erase j).erase l, U i) *
            (‖A j - C j‖ * ‖C l - D l‖ + ‖A l - B l‖ * ‖B j - D j‖) ≤
          (((k + 1 : ℕ) : ℝ) ^ 2) * ((2 * M * M * C_sw1 * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
            dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ))) := by
        calc _ ≤ ∑ j ∈ range (k + 1), ∑ l ∈ (range (k + 1)).erase j,
              (2 * M * M * C_sw1 * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
                dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ)) :=
              Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl => hdouble_jl j hj l hl
          _ ≤ ∑ j ∈ range (k + 1), ((k + 1 : ℕ) : ℝ) *
              ((2 * M * M * C_sw1 * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
                dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ))) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : (((range (k + 1)).erase j).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
                exact_mod_cast (Finset.card_erase_le.trans (by simp))
              exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) (dpow_nonneg n _))
          _ = (((k + 1 : ℕ) : ℝ) ^ 2) * _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hk1_le_sq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
      have hk_le_u : k ≤ unionLen [a, z, q] := by
        have h1 : k ≤ k * L := Nat.le_mul_of_pos_right k (by omega)
        have h2 := unionLen_ge_second a z [q]; omega
      have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + (unionLen [a, z, q] : ℝ)) ^ 2 := by
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ 1 + (unionLen [a, z, q] : ℝ) := by
          have : (k : ℝ) ≤ (unionLen [a, z, q] : ℝ) := by exact_mod_cast hk_le_u
          push_cast; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
      have hC_le : C6_main ≤ C6 := le_max_right _ _
      have htot : ‖(∏ j ∈ range (k + 1), A j - ∏ j ∈ range (k + 1), C j) -
            (∏ j ∈ range (k + 1), B j - ∏ j ∈ range (k + 1), D j)‖ ≤
          ((M * C_sw2 + 2 * M * C_sw1 * C_q1 + 2 * M * M * C_sw1 * C_q1) * U_tail *
            ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
            ((((k + 1 : ℕ) : ℝ) ^ 2) * dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ))) := by
        have hs1' := hs1.trans (mul_le_mul_of_nonneg_right hk1_le_sq (mul_nonneg (by positivity) (dpow_nonneg n _)))
        calc _ ≤ _ := htel
          _ ≤ _ := add_le_add hs1' hs2
          _ = _ := by ring
      calc _ ≤ _ := htot
        _ ≤ ((M * C_sw2 + 2 * M * C_sw1 * C_q1 + 2 * M * M * C_sw1 * C_q1) * U_tail *
              ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
              ((1 + (unionLen [a, z, q] : ℝ)) ^ 2 * dpow n ((1 - σ) * (unionLen [a, z, q] : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (dpow_nonneg n _)) (by positivity)
        _ ≤ ((M * C_sw2 + 2 * M * C_sw1 * C_q1 + 2 * M * M * C_sw1 * C_q1) * U_tail *
              ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) *
              (C_abs2 * dpow n ((1 - ε) * (unionLen [a, z, q] : ℝ))) :=
              mul_le_mul_of_nonneg_left (habs2 (unionLen [a, z, q])) (by positivity)
        _ = C6_main * dpow n ((1 - ε) * (unionLen [a, z, q] : ℝ)) := by dsimp [C6_main]; ring
        _ ≤ C6 * dpow n ((1 - ε) * (unionLen [a, z, q] : ℝ)) := mul_le_mul_of_nonneg_right hC_le (dpow_nonneg n _)
    · have hz0 : z ∉ nodes (actT b T0 stopped st₀) := fun h => hz (hnodes_u.2 h)
      have h1 : z4C L b T0 stopped st₁ ov σu σs w z = 0 := by unfold z4C; exact if_neg hz
      have h2 : z4C L b T0 stopped st₁ none σu σs w z = 0 := by unfold z4C; exact if_neg hz
      have h3 : z4C L b T0 stopped st₀ ov σu σs w z = 0 := by unfold z4C; exact if_neg hz0
      have h4 : z4C L b T0 stopped st₀ none σu σs w z = 0 := by unfold z4C; exact if_neg hz0
      dsimp only [nablaQ]; rw [h1, h2, h3, h4, sub_self, norm_zero]
      exact mul_nonneg hC6_0 (dpow_nonneg n _)

end CaseCBounds

/-! ## 8. Cases `(a)`, `(b)`, `(d)` and main theorem `z6_switch_diff_proof` -/

section MainTheorem

variable {n : ℕ}

private lemma chainPath_prefix (J : ℕ → Fin (n + 1)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    SC.Phi.K4.chainPath J r₁ <+: SC.Phi.K4.chainPath J r₂ := by
  unfold SC.Phi.K4.chainPath
  have hr : List.range r₁ <+: List.range r₂ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => simp
    | succ d ih =>
        rw [← Nat.add_assoc, List.range_succ]
        exact (ih (Nat.le_add_right _ _)).trans (List.prefix_append _ _)
  exact hr.map J

private lemma k4case2_cur_to_orig {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} {T0 : PTree n}
    {J : ℕ → Fin (n + 1)} {stopped : Pos n → Bool} :
    (SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .a →
      la L (lamK ω g Bbuf) = 0 ∧ k4a L Bbuf ω g J = [] ∧
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun _ => False) = .a) ∧
    (SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .b →
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun _ => False) = .b) ∧
    (SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .d →
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun _ => False) = .c ∧
      ∃ y : Pos n, stopped y = true ∧ y <+: k4a L Bbuf ω g J) ∧
    (SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c →
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun _ => False) = .c) := by
  unfold SC.Phi.K4.k4case2
  dsimp only
  by_cases h1 : la L (lamK ω g Bbuf) = 0
  · simp [h1, k4a, SC.Phi.K4.chainPath]
  · by_cases h2 : (∃ k ≤ la L (lamK ω g Bbuf) / L, SC.Phi.K4.notRegAt L b T0 J k) ∨
        ∃ j ≤ la L (lamK ω g Bbuf), SC.Phi.K4.exitsAt T0 J j
    · simp [h1, h2]
    · by_cases h3 : ∃ k ≤ la L (lamK ω g Bbuf) / L, stopped (SC.Phi.K4.chainPath J (k * L)) = true
      · have hex : ∃ y : Pos n, stopped y = true ∧ y <+: k4a L Bbuf ω g J := by
          obtain ⟨k, hk, hst⟩ := h3
          exact ⟨SC.Phi.K4.chainPath J (k * L), hst,
            chainPath_prefix J (le_trans (Nat.mul_le_mul_right L hk) (Nat.div_mul_le_self _ _))⟩
        simp [h1, h2, h3, hex]
      · simp [h1, h2, h3]

private lemma nablaQ_k3C_orig_bound {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} {α C_K6 : ℝ}
    (hCK6 : 0 ≤ C_K6) {T0 : PTree n} (hbal : Balanced 4 T0) {J : ℕ → Fin (n + 1)}
    {st : Pos n → Bool} {σu : Bool} {σs : Pos n → Bool} {q z : Pos n}
    (hFeas : TFeas T0 σu σs)
    (hcase : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun _ => False) = .c)
    (hK6st : K6SwitchTerm n α L b C_K6) :
    ‖nablaQ (fun st' => (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false))
        (some (k4a L Bbuf ω g J, pN n)) σu σs z : ℂ)) st q‖ ≤
      C_K6 * dpow n (α * (unionLen [z, q] : ℝ)) ∧
    ‖nablaQ (fun st' => (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false))
        (some (k4a L Bbuf ω g J, pN n)) σu σs z : ℂ) -
        (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) none σu σs z : ℂ)) st q‖ ≤
      C_K6 * dpow n (α * (unionLen [z, q, k4a L Bbuf ω g J] : ℝ)) := by
  by_cases hq : q ∈ leaves T0
  · let st₀ := Function.update st q false
    have hst1 : Function.update st₀ q true = Function.update st q true := by
      funext x; by_cases hx : x = q <;> simp [st₀, hx]
    have hStopF : StopOK L b T0 (fun _ => false) := fun _ h => by simp at h
    have hcaseF : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => (fun _ => false) p = true) = .c := by
      simpa using hcase
    have hK := hK6st T0 hbal (fun _ => false) hStopF st₀ σu σs q
      (by rwa [shortAt_false])
      (by rw [actT, shortAt_false]; exact TFeas_promAt hFeas)
      (by rw [actT, shortAt_false]; exact TFeas_promAt hFeas)
      Bbuf ω g J hcaseF z
    simp only [actT, shortAt_false, hst1] at hK
    constructor
    · dsimp only [nablaQ]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hK.1
    · dsimp only [nablaQ]
      have heq : (k3C L (promAt T0 (Function.update st q true)) (isRegOf L b T0 (fun _ => false))
            (some (k4a L Bbuf ω g J, pN n)) σu σs z : ℂ) -
          (k3C L (promAt T0 (Function.update st q true)) (isRegOf L b T0 (fun _ => false)) none σu σs z : ℂ) -
          ((k3C L (promAt T0 st₀) (isRegOf L b T0 (fun _ => false))
            (some (k4a L Bbuf ω g J, pN n)) σu σs z : ℂ) -
          (k3C L (promAt T0 st₀) (isRegOf L b T0 (fun _ => false)) none σu σs z : ℂ)) =
          -((((k3C L (promAt T0 st₀) (isRegOf L b T0 (fun _ => false))
              (some (k4a L Bbuf ω g J, pN n)) σu σs z -
            k3C L (promAt T0 (Function.update st q true)) (isRegOf L b T0 (fun _ => false))
              (some (k4a L Bbuf ω g J, pN n)) σu σs z) -
            (k3C L (promAt T0 st₀) (isRegOf L b T0 (fun _ => false)) none σu σs z -
            k3C L (promAt T0 (Function.update st q true)) (isRegOf L b T0 (fun _ => false)) none σu σs z) : ℝ) : ℂ)) := by
        push_cast; ring
      change ‖_‖ ≤ _
      rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact hK.2
  · have hprom_eq : promAt T0 (Function.update st q true) = promAt T0 (Function.update st q false) :=
      promAt_congr_on_leaves T0 _ _ fun e he => by
        have hne : e ≠ q := fun h => hq (h ▸ he)
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
    simp only [nablaQ, hprom_eq, sub_self, norm_zero]
    exact ⟨mul_nonneg hCK6 (dpow_nonneg n _), mul_nonneg hCK6 (dpow_nonneg n _)⟩

/-- Frozen target node `z6_switch_diff` (`SCShortNodes.lean:87–90`, `shortening.md:66, 95–101`). -/
theorem z6_switch_diff_proof (n : ℕ) :
    Z5DiskStmt n → Z7Stmt n → Z6UnswitchedStmt n → Z6SwitchDiffStmt n := by
  intro hZ5 hZ7 hU hd hK1 hK1r hK6 hLayout hK4c lam ε hε hε1 hlam hlam1
  let σ : ℝ := min (ε / 4) (min lam (1 / 2))
  have hσ : 0 < σ := lt_min (by linarith) (lt_min hlam (by norm_num))
  have hσ1 : σ < 1 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
  have hσε : σ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hσlam : σ ≤ 4 * lam := le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  obtain ⟨L₀_K1, hL₀_K1, hK1_L⟩ := hK1 (1 - σ) (by linarith)
  obtain ⟨L₀_K6, b₀_K6, hL₀_K6, hb₀_K6, hK6_Lb⟩ := hK6 (1 - ε) (by linarith)
  obtain ⟨L₀_Z5, hL₀_Z5, hZ5_L⟩ := hZ5 hd hK1 hK1r hLayout lam σ hσ hσ1 hσlam hlam1
  obtain ⟨L₀_Z7, hL₀_Z7, hZ7_L⟩ := hZ7 hd hK1 hK1r hLayout lam σ hσ hσ1 hσlam hlam1
  obtain ⟨L₀_Z7h, hL₀_Z7h, hZ7h_L⟩ := hZ7 hd hK1 hK1r hLayout lam (σ / 2) (by linarith) (by linarith) (by linarith) hlam1
  obtain ⟨L₀_U, hL₀_U, hU_L⟩ := hU hd hK1 hK1r hK6 hLayout lam ε hε hε1 hlam hlam1
  let L₀ : ℕ := max L₀_K1 (max L₀_K6 (max L₀_Z5 (max L₀_Z7 (max L₀_Z7h L₀_U))))
  refine ⟨L₀, le_trans hL₀_K1 (le_max_left _ _), fun L hL_ge => ?_⟩
  have hL_K1 : L₀_K1 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_K6 : L₀_K6 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
  have hL_Z5 : L₀_Z5 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge
  have hL_Z7 : L₀_Z7 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
  have hL_Z7h : L₀_Z7h ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hL_ge
  have hL_U : L₀_U ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hL_ge
  have hL : 1 ≤ L := le_trans hL₀_K1 hL_K1
  obtain ⟨r_K1, M, hr_K1, hM0, hblkA_K1, hblkC_K1, hfullV_K1, b₀_K1, hb₀_K1, _⟩ := hK1_L L hL_K1
  obtain ⟨r_Z5, hr_Z5, b₀_Z5, hb₀_Z5, hZ5_b⟩ := hZ5_L L hL_Z5
  obtain ⟨b₀_Z7, hb₀_Z7, hZ7_b⟩ := hZ7_L L hL_Z7
  obtain ⟨b₀_Z7h, hb₀_Z7h, hZ7h_b⟩ := hZ7h_L L hL_Z7h
  obtain ⟨b₀_U, hb₀_U, hU_b⟩ := hU_L L hL_U
  obtain ⟨r₁, hr₁, hr₁_le, hpsi_diff1, hpsi_lip1⟩ := psi_lip_near_neut hd σ hσ L r_K1 hr_K1
  let r_eff : ℝ := min 2 (min r_K1 (min r_Z5 r₁))
  have hr_eff : 0 < r_eff := lt_min (by norm_num) (lt_min hr_K1 (lt_min hr_Z5 hr₁))
  have hr_eff_le2 : r_eff ≤ 2 := min_le_left _ _
  have hr_eff_K1 : r_eff ≤ r_K1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_eff_r1 : r_eff ≤ r₁ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨C_w, hCw0, hsand_w_all⟩ := SCAng.sand_width hd
  obtain ⟨C_n, hCn0, hsand_n_all⟩ := SC.Proj.K5.sandI_near hd
  let K_s : ℝ := max C_w C_n
  have hKs0 : 0 ≤ K_s := le_trans hCw0 (le_max_left _ _)
  let b₀_sand : ℕ := Nat.ceil ((8 * K_s / r_eff) ^ 2) + 2
  let b₀ : ℕ := max b₀_sand (max b₀_K6 (max b₀_Z5 (max b₀_Z7 (max b₀_Z7h b₀_U))))
  refine ⟨b₀, le_trans (by omega : 2 ≤ b₀_sand) (le_max_left _ _), fun b hb_ge => ?_⟩
  have hb_sand : b₀_sand ≤ b := le_trans (le_max_left _ _) hb_ge
  have hb_K6 : b₀_K6 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb_ge
  have hb_Z5 : b₀_Z5 ≤ b := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hb_ge
  have hb_Z7 : b₀_Z7 ≤ b := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hb_ge
  have hb_Z7h : b₀_Z7h ≤ b := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hb_ge
  have hb_U : b₀_U ≤ b := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hb_ge
  have hb : 2 ≤ b := le_trans (by omega : 2 ≤ b₀_sand) hb_sand
  have hsqrt_gt : 8 * K_s / r_eff < Real.sqrt (b : ℝ) := by
    have hlt1 : (8 * K_s / r_eff) ^ 2 < (b : ℝ) := by
      have hceil : (8 * K_s / r_eff) ^ 2 ≤ (Nat.ceil ((8 * K_s / r_eff) ^ 2) : ℝ) := Nat.le_ceil _
      have hbR : ((Nat.ceil ((8 * K_s / r_eff) ^ 2) + 2 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_sand
      push_cast at hbR; linarith
    have h0 : 0 ≤ 8 * K_s / r_eff := by positivity
    rw [← Real.sqrt_sq h0]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt1
  have hsqrt_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hsand_w : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| < r_eff / 8 := by
    have h1 := hsand_w_all b (by omega)
    have h2 : C_w / Real.sqrt (b : ℝ) ≤ K_s / Real.sqrt (b : ℝ) :=
      div_le_div_of_nonneg_right (le_max_left _ _) hsqrt_pos.le
    have h3 : K_s / Real.sqrt (b : ℝ) < r_eff / 8 := by
      rw [div_lt_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 8)]
      have h4 := (div_lt_iff₀ hr_eff).mp hsqrt_gt
      linarith
    linarith
  have hsand_near : ∀ x ∈ SCAng.sandI (n + 1) b, |x - pN n| < r_eff / 4 := by
    intro x hx
    have h1 : |x - pN n| ≤ C_n / Real.sqrt (b : ℝ) := by
      simpa [pN] using hsand_n_all b (by omega) x hx
    have h2 : C_n / Real.sqrt (b : ℝ) ≤ K_s / Real.sqrt (b : ℝ) :=
      div_le_div_of_nonneg_right (le_max_right _ _) hsqrt_pos.le
    have h3 : K_s / Real.sqrt (b : ℝ) < r_eff / 8 := by
      rw [div_lt_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 8)]
      have h4 := (div_lt_iff₀ hr_eff).mp hsqrt_gt
      linarith
    linarith
  obtain ⟨τ_Z5, hτ_Z5, hZ5_main⟩ := hZ5_b b hb_Z5
  obtain ⟨τ_Z7, C_z7, hτ_Z7, hCz7, hZ7_main⟩ := hZ7_b b hb_Z7
  obtain ⟨τ_Z7h, C_z7h, hτ_Z7h, hCz7h, hZ7h_main⟩ := hZ7h_b b hb_Z7h
  obtain ⟨τ_U, C_U, hτ_U, hCU, hU_main⟩ := hU_b b hb_U
  obtain ⟨C_K6, hCK6, hK6_all⟩ := hK6_Lb L hL_K6 b hb_K6
  obtain ⟨M_last, hMl0, hlC_bdd⟩ := lastC_bdd n (Blast L b)
  obtain ⟨C_abs1, hCabs1, habs1⟩ := poly_dpow_absorb (n := n) hd (show 1 - ε < 1 - σ by linarith) 1
  obtain ⟨C_abs2, hCabs2, habs2⟩ := poly_dpow_absorb (n := n) hd (show 1 - ε < 1 - σ by linarith) 2
  have hd_gt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  have hexp_gt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) :=
    Real.one_lt_rpow hd_gt1 (mul_pos (by linarith) (by positivity))
  let τ_contr : ℝ := (((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) - 1) / 2
  have hτ_contr_pos : 0 < τ_contr := by dsimp [τ_contr]; linarith
  let τ : ℝ := min 1 (min τ_contr (min τ_Z5 (min τ_Z7 (min τ_Z7h τ_U))))
  have hτ_pos : 0 < τ :=
    lt_min zero_lt_one (lt_min hτ_contr_pos (lt_min hτ_Z5 (lt_min hτ_Z7 (lt_min hτ_Z7h hτ_U))))
  have hτ_le1 : τ ≤ 1 := min_le_left _ _
  have hτ_le_contr : τ ≤ τ_contr := le_trans (min_le_right _ _) (min_le_left _ _)
  have hτ_le_Z5 : τ ≤ τ_Z5 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hτ_le_Z7 : τ ≤ τ_Z7 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hτ_le_Z7h : τ ≤ τ_Z7h := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hτ_le_U : τ ≤ τ_U := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hτ_contr : (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) ≤ dpow n ((1 - σ / 4) * (L : ℝ)) := by
    have h1 : 1 + τ ≤ ((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) := by dsimp [τ_contr] at hτ_le_contr; linarith
    have hdpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ))
        ≤ ((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) * dpow n ((1 - σ / 8) * (L : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (dpow_nonneg n _)
      _ = dpow n ((1 - σ / 4) * (L : ℝ)) := by
            unfold dpow; rw [← Real.rpow_add hdpos]; congr 1; ring
  have hsub_K1 : ball (neut n L) r_eff ⊆ ball (neut n L) r_K1 := ball_subset_ball hr_eff_K1
  have hsub_r1 : ball (neut n L) r_eff ⊆ ball (neut n L) r₁ := ball_subset_ball hr_eff_r1
  have hblkA_eff : ∀ (τp : Pos n → Bool) (s : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τp s) (ball (neut n L) r_eff) ∧
      (∀ x ∈ ball (neut n L) r_eff, ‖blkA (𝕜 := ℂ) L (extV x) τp s‖ ≤ dpow n ((1 - σ) * (L : ℝ))) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τp s) x‖ ≤ M := fun τp s =>
    ⟨(hblkA_K1 τp s).1.mono hsub_K1, fun x hx => (hblkA_K1 τp s).2.1 x (hsub_K1 hx),
      fun d hd2 x hx => (hblkA_K1 τp s).2.2 d hd2 x (hsub_K1 hx)⟩
  have hblkC_eff : ∀ (τp : Pos n → Bool) (γ : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τp γ) (ball (neut n L) r_eff) ∧
      ∀ d : ℕ, d ≤ 2 → ∀ x ∈ ball (neut n L) r_eff,
        ‖iteratedFDeriv ℂ d (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) τp γ) x‖ ≤ M := fun τp γ =>
    ⟨(hblkC_K1 τp γ).1.mono hsub_K1, fun d hd2 x hx => (hblkC_K1 τp γ).2 d hd2 x (hsub_K1 hx)⟩
  have hpsi_diff_eff : DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x)) (ball (neut n L) r_eff) :=
    hpsi_diff1.mono hsub_r1
  have hpsi_lip_eff : ∀ x ∈ ball (neut n L) r_eff, ∀ y ∈ ball (neut n L) r_eff,
      ‖fullV (𝕜 := ℂ) L (extV x) - fullV (𝕜 := ℂ) L (extV y)‖ ≤
        dpow n ((1 - σ / 8) * (L : ℝ)) * ∑ s : ShellIx n L, ‖x s - y s‖ :=
    fun x hx y hy => hpsi_lip1 x (hsub_r1 hx) y (hsub_r1 hy)
  have hpsi_D2_eff : ∀ x ∈ ball (neut n L) r_eff,
      ‖iteratedFDeriv ℂ 2 (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x)) x‖ ≤ M :=
    fun x hx => hfullV_K1.2 2 (by omega) x (hsub_K1 hx)
  obtain ⟨C_sw1, hCsw1, hsw1_main⟩ :=
    prop_switch_first_abs hd hK1r hLayout hL hb hσ hσ1 hr_eff hr_eff_le2 hτ_pos hτ_le1 hτ_contr hpsi_lip_eff
  obtain ⟨C_sw2, hCsw2, hsw2_main⟩ :=
    prop_switch_mixed hd hK1r hLayout hL hb hσ hσ1 hr_eff hr_eff_le2 hM0 hτ_pos hτ_le1 hCz7h
      hτ_contr hpsi_diff_eff hpsi_lip_eff hpsi_D2_eff
  let U_tail : ℝ := max 1 (max M M_last)
  let C_q1 : ℝ := max C_z7 (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b))
  let C1 : ℝ := U_tail * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)
  let C2 : ℝ := max (C1 + C_K6) (2 * M * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * C_abs1)
  let C3 : ℝ := M * C_sw1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * C_abs1
  let C4 : ℝ := max (2 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * Blast L b))
    (M * C_q1 * U_tail * ((n + 1 : ℕ) : ℝ) ^ (2 * L + Blast L b) * C_abs1)
  let C5_main : ℝ := ((M * C_z7 + 4 * M * C_q1 + 4 * M * M * C_q1) * U_tail *
    ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) * C_abs2
  let C5 : ℝ := max (C4 + C_K6) (max (2 * C2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) C5_main)
  let C6_main : ℝ := ((M * C_sw2 + 2 * M * C_sw1 * C_q1 + 2 * M * M * C_sw1 * C_q1) * U_tail *
    ((n + 1 : ℕ) : ℝ) ^ (4 * L + Blast L b)) * C_abs2
  let C6 : ℝ := max (2 * C3 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) C6_main
  let C : ℝ := max (C_U + C_K6) (max C1 (max C2 (max C3 (max C4 (max C5 C6)))))
  have hC0 : 0 ≤ C := le_trans (add_nonneg hCU hCK6) (le_max_left _ _)
  have hCU_le : C_U ≤ C := le_trans (le_add_of_nonneg_right hCK6) (le_max_left _ _)
  have hCUK6_le : C_U + C_K6 ≤ C := le_max_left _ _
  have hC1_le : C1 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2_le : C2 ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC3_le : C3 ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hC4_le : C4 ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hC5_le : C5 ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  have hC6_le : C6 ≤ C := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  refine ⟨τ, C, hτ_pos, hC0, ?_⟩
  intro Bbuf ω hω0 hω1 T0 hbal Ostar mult isWit θ hθ hmult W stopped S J st σu σs hFeas w hw
  have hw_U : ‖w‖ ≤ 1 + τ_U := hw.trans (by linarith)
  have hw_Z5 : ‖w‖ ≤ 1 + τ_Z5 := hw.trans (by linarith)
  have hw_Z7 : ‖w‖ ≤ 1 + τ_Z7 := hw.trans (by linarith)
  have hw_Z7h : ‖w‖ ≤ 1 + τ_Z7h := hw.trans (by linarith)
  have hU_inst := hU_main Bbuf ω hω0 hω1 T0 hbal Ostar mult isWit θ hθ hmult J st σu σs hFeas w hw_U
  have hStopF : StopOK L b T0 (fun _ => false) := fun _ h => by simp at h
  -- Shared Case `(c)` helper yielding all 6 bounds at a fixed `g, z` (and `q`)
  have hCaseC_core : ∀ (g : ℕ),
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c →
      (∀ z : Pos n,
        ‖z4K L b Bbuf ω (some g) T0 J stopped st σu σs w z‖ ≤ C * dpow n ((1 - ε) * (unionLen [z] : ℝ)) ∧
        ‖z4DO_K L b Bbuf ω (some g) T0 J stopped st σu σs w z‖ ≤ C * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) ∧
        ‖z4Delta L b Bbuf ω g T0 J stopped st σu σs w z‖ ≤ C * dpow n ((1 - ε) * (switchUnionLen L Bbuf ω g J [z] : ℝ))) ∧
      (∀ (q : Pos n), q ∈ leaves (shortAt b T0 stopped) → ∀ z : Pos n,
        ‖nablaQ (fun st' => z4K L b Bbuf ω (some g) T0 J stopped st' σu σs w z) st q‖ ≤
          C * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) ∧
        ‖nablaQ (fun st' => z4DO_K L b Bbuf ω (some g) T0 J stopped st' σu σs w z) st q‖ ≤
          C * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) ∧
        ‖nablaQ (fun st' => z4Delta L b Bbuf ω g T0 J stopped st' σu σs w z) st q‖ ≤
          C * dpow n ((1 - ε) * (switchUnionLen L Bbuf ω g J [z, q] : ℝ))) := by
    intro g hcur
    have horig := k4case2_cur_to_orig.2.2.2 hcur
    have hcaseF : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => (fun _ => false) p = true) = .c := by
      simpa using horig
    let a := k4a L Bbuf ω g J
    let ov := some (a, pN n)
    have hreach_cur : Reach L (isRegOf L b T0 stopped) a := hK4c hL hcur
    have hreach_orig : Reach L (isRegOf L b T0 (fun _ => false)) a := hK4c hL hcaseF
    obtain ⟨m, hm1, halen, hreg_a⟩ := id hreach_cur
    have hroot : isRegOf L b T0 stopped [] = true := by simpa using hreg_a 0 (by omega)
    have hov_dvd : L ∣ a.length := ⟨m, by rw [halen, mul_comm]⟩
    have hov_ok : ∀ ov' : Option (Pos n × ℝ), (ov' = none ∨ ov' = ov) → OvOK L b T0 stopped ov' := by
      intro ov' hov' a' pa' h
      rcases hov' with rfl | rfl
      · cases h
      · dsimp only [ov] at h; cases h; exact ⟨rfl, hreach_cur⟩
    have hz5_all : ∀ st' : Pos n → Bool, ∀ ov' : Option (Pos n × ℝ), (ov' = none ∨ ov' = ov) →
        ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv ov' u →
        ‖z4f L b T0 stopped st' ov' σs w u - (tf (promAt T0 st') σs ov' u : ℂ)‖ ≤
          |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
            ∑ y ∈ S.filter (fun y => u <+: y), dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)) :=
      fun st' ov' hov' => (hZ5_main T0 hbal Ostar mult isWit θ hθ hmult st' σs ov' (hov_ok ov' hov')).2 w hw_Z5 |>.1
    have hball_all : ∀ st' : Pos n → Bool, ∀ ov' : Option (Pos n × ℝ), (ov' = none ∨ ov' = ov) →
        ∀ v : Pos n, isRegOf L b T0 stopped v = true → NotBelowOv ov' v →
          (∀ a' pa', ov' = some (a', pa') → v ≠ a') →
          (fun s : ShellIx n L => (tf (promAt T0 st') σs ov' (v ++ s.1) : ℂ)) ∈ ball (neut n L) (r_eff / 2) ∧
          (fun s : ShellIx n L => z4f L b T0 stopped st' ov' σs w (v ++ s.1)) ∈ ball (neut n L) (r_eff / 2) :=
      fun st' ov' hov' v hv hnb hne =>
        shell_mem_ball_half hd hL hb hlam hlam1 hσlam hr_eff hsand_near hsand_w hbal hθ hmult
          (hov_ok ov' hov') (hz5_all st' ov' hov') hv hnb hne
    have hK_eq : ∀ st' z, z4K L b Bbuf ω (some g) T0 J stopped st' σu σs w z =
        z4C L b T0 stopped st' ov σu σs w z := fun st' z => by simp [z4K, hcur, ov, a]
    have hKOrig_eq : ∀ st' z, z4KOrig L b Bbuf ω (some g) T0 J st' σu σs z =
        (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) ov σu σs z : ℂ) := fun st' z => by
      simp [z4KOrig, k4C, horig, ov, a]
    have hDelta_eq : ∀ st' z, z4Delta L b Bbuf ω g T0 J stopped st' σu σs w z =
        z4C L b T0 stopped st' ov σu σs w z - z4C L b T0 stopped st' none σu σs w z := fun st' z => by
      simp [z4Delta, z4K, hcur, ov, a]
    have hDO_eq : ∀ st' z, z4DO_K L b Bbuf ω (some g) T0 J stopped st' σu σs w z =
        z4C L b T0 stopped st' ov σu σs w z -
        (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) ov σu σs z : ℂ) := fun st' z => by
      simp [z4DO_K, hK_eq, hKOrig_eq]
    have hsw1_st : ∀ st' : Pos n → Bool, ∀ j ≤ m,
        ‖z4f L b T0 stopped st' ov σs w (a.take (j * L)) - z4f L b T0 stopped st' none σs w (a.take (j * L))‖ ≤
          C_sw1 * dpow n ((1 - 3 * σ / 8) * (((m - j) * L : ℕ) : ℝ)) :=
      fun st' => hsw1_main hw hreach_cur (hball_all st') m hm1 halen hreg_a
    constructor
    · intro z
      rw [hK_eq, hDO_eq, hDelta_eq]
      by_cases haz : a <+: z
      · have hz4_0 : z4C L b T0 stopped st ov σu σs w z = 0 := z4C_eq_zero_of_ov_prefix hL hreach_cur haz
        have hk3_0 : k3C L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) ov σu σs z = 0 :=
          k3C_eq_zero_of_ov_prefix hL hreach_orig haz
        refine ⟨by rw [hz4_0, norm_zero]; exact mul_nonneg hC0 (dpow_nonneg n _),
          by rw [hz4_0, hk3_0, Complex.ofReal_zero, sub_self, norm_zero]; exact mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => dpow_nonneg n _), ?_⟩
        rw [hz4_0, zero_sub, norm_neg]
        have hu1 := (hU_inst.1 z).1
        have hsu : switchUnionLen L Bbuf ω g J [z] = unionLen [z] :=
          unionLen_pair_eq_right_of_prefix haz
        rw [hsu]
        exact hu1.trans (mul_le_mul_of_nonneg_right hCU_le (dpow_nonneg n _))
      · have hk6_z : ∀ st' : Pos n → Bool,
            |k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) ov σu σs z| ≤
              C_K6 * dpow n ((1 - ε) * (z.length : ℝ)) := fun st' => by
          have hk := (hK6_all.2.2.1 T0 hbal (fun _ => false) hStopF st' σu σs
            (by rw [actT, shortAt_false]; exact TFeas_promAt hFeas) Bbuf ω g J hcaseF z).1
          simpa [actT, shortAt_false, ov, a] using hk
        have hb1 := caseC_bound1 (σu := σu) hd hL hb hε hε1 hσ hσ1 hσε.le hr_eff hM0 hMl0 hlC_bdd hblkA_eff hblkC_eff
          hbal hroot haz (fun v hv hnb hne => (hball_all st ov (Or.inr rfl) v hv hnb (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hne)).2)
        have hb2 := caseC_bound2 (σu := σu) hd hK1r hL hb hε hε1 hσ hσ1 hσε hr_eff hr_eff_le2 hM0 hMl0 hCK6 hCabs1 habs1
          hsand_w hlC_bdd hblkA_eff hblkC_eff hbal hroot hov_dvd haz (hk6_z st)
          (fun v hv hnb hne => hball_all st ov (Or.inr rfl) v hv hnb (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hne))
          (hz5_all st ov (Or.inr rfl))
        have hb3 := caseC_bound3 (σu := σu) hd hL hb hε hε1 hσ hσ1 hσε hr_eff hM0 hMl0 hCsw1 hCabs1 habs1
          hlC_bdd hblkA_eff hblkC_eff hbal hroot halen haz
          (fun ov' hov' v hv hnb hne => (hball_all st ov' hov' v hv hnb hne).2) (hsw1_st st)
        exact ⟨hb1.trans (mul_le_mul_of_nonneg_right hC1_le (dpow_nonneg n _)),
          hb2.trans (mul_le_mul_of_nonneg_right hC2_le (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)),
          hb3.trans (mul_le_mul_of_nonneg_right hC3_le (dpow_nonneg n _))⟩
    · intro q hq_leaf z
      have hK_fun : (fun st' => z4K L b Bbuf ω (some g) T0 J stopped st' σu σs w z) =
          (fun st' => z4C L b T0 stopped st' ov σu σs w z) := funext fun st' => hK_eq st' z
      have hDO_fun : (fun st' => z4DO_K L b Bbuf ω (some g) T0 J stopped st' σu σs w z) =
          (fun st' => z4C L b T0 stopped st' ov σu σs w z -
            (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) ov σu σs z : ℂ)) :=
        funext fun st' => hDO_eq st' z
      have hDelta_fun : (fun st' => z4Delta L b Bbuf ω g T0 J stopped st' σu σs w z) =
          (fun st' => z4C L b T0 stopped st' ov σu σs w z - z4C L b T0 stopped st' none σu σs w z) :=
        funext fun st' => hDelta_eq st' z
      rw [hK_fun, hDO_fun, hDelta_fun]
      by_cases haz : a <+: z
      · have hz4_0 : ∀ st', z4C L b T0 stopped st' ov σu σs w z = 0 := fun st' => z4C_eq_zero_of_ov_prefix hL hreach_cur haz
        have hk3_0 : ∀ st', k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) ov σu σs z = 0 :=
          fun st' => k3C_eq_zero_of_ov_prefix hL hreach_orig haz
        refine ⟨by simp only [nablaQ, hz4_0, sub_self, norm_zero]; exact mul_nonneg hC0 (dpow_nonneg n _),
          by simp only [nablaQ, hz4_0, hk3_0, Complex.ofReal_zero, sub_self, norm_zero]; exact mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => dpow_nonneg n _), ?_⟩
        have hneg : nablaQ (fun st' => z4C L b T0 stopped st' ov σu σs w z - z4C L b T0 stopped st' none σu σs w z) st q =
            -nablaQ (fun st' => z4K L b Bbuf ω none T0 J stopped st' σu σs w z) st q := by
          dsimp only [nablaQ, z4K]; rw [hz4_0, hz4_0]; ring
        rw [hneg, norm_neg]
        have hu := (hU_inst.2.1 q hq_leaf z).1
        have hsu : switchUnionLen L Bbuf ω g J [z, q] = unionLen [z, q] :=
          unionLen_triple_eq_tail_of_prefix haz
        rw [hsu]
        exact hu.trans (mul_le_mul_of_nonneg_right hCU_le (dpow_nonneg n _))
      · have hk6_z : ∀ st' : Pos n → Bool,
            |k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) ov σu σs z| ≤
              C_K6 * dpow n ((1 - ε) * (z.length : ℝ)) := fun st' => by
          have hk := (hK6_all.2.2.1 T0 hbal (fun _ => false) hStopF st' σu σs
            (by rw [actT, shortAt_false]; exact TFeas_promAt hFeas) Bbuf ω g J hcaseF z).1
          simpa [actT, shortAt_false, ov, a] using hk
        have hk6_q := (nablaQ_k3C_orig_bound hCK6 hbal hFeas horig hK6_all.2.2.2 (st := st) (q := q) (z := z)).1
        have hZ7_inst : ∀ ov' : Option (Pos n × ℝ), (ov' = none ∨ ov' = ov) →
            ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv ov' u → u <+: q →
              (‖nablaQ (fun st' => z4f L b T0 stopped st' ov' σs w u) st q‖ +
                ‖nablaQ (fun st' => (tf (promAt T0 st') σs ov' u : ℂ)) st q‖ ≤
                  C_z7 * dpow n ((1 - σ) * (unionLenFrom u [q] : ℝ))) ∧
              (‖nablaQ (fun st' => z4f L b T0 stopped st' ov' σs w u -
                  (tf (promAt T0 st') σs ov' u : ℂ)) st q‖ ≤
                C_z7 * ∑ y ∈ S.filter (fun y => u <+: y),
                  dpow n ((1 - σ) * (unionLenFrom u [q, y] : ℝ))) :=
          fun ov' hov' => hZ7_main T0 hbal Ostar mult isWit θ hθ hmult st σs ov' (hov_ok ov' hov') q hq_leaf w hw_Z7
        have hZ7h_none : ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → u <+: q →
            ‖nablaQ (fun st' => z4f L b T0 stopped st' none σs w u) st q‖ +
              ‖nablaQ (fun st' => (tf (promAt T0 st') σs none u : ℂ)) st q‖ ≤
                C_z7h * dpow n ((1 - σ / 2) * (unionLenFrom u [q] : ℝ)) :=
          fun u hu hru huq =>
            (hZ7h_main T0 hbal Ostar mult isWit θ hθ hmult st σs none (hov_ok none (Or.inl rfl)) q hq_leaf w hw_Z7h
              u hu hru (fun _ _ h => nomatch h) huq).1
        have hsw2_inst := hsw2_main hbal hw hq_leaf hreach_cur hball_all hZ7h_none m hm1 halen hreg_a
        have hb4 := caseC_bound4 (σu := σu) hd hL hb hε hε1 hσ hσ1 hσε hr_eff hr_eff_le2 hM0 hMl0 hCz7 hCabs1 habs1
          hlC_bdd hblkA_eff hblkC_eff hbal hq_leaf hroot hov_dvd haz
          (fun st' v hv hnb hne => hball_all st' ov (Or.inr rfl) v hv hnb (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hne))
          (fun u hu hru hnb huq => (hZ7_inst ov (Or.inr rfl) u hu hru hnb huq).1)
        have hb5 := caseC_bound5 (σu := σu) hd hK1r hL hb hε hε1 hσ hσ1 hσε hr_eff hr_eff_le2 hM0 hMl0 hCz7 hCK6
          hCabs1 hCabs2 habs1 habs2 hsand_w hlC_bdd hblkA_eff hblkC_eff hbal hq_leaf hroot hov_dvd haz
          hk6_z hk6_q
          (fun st' v hv hnb hne => hball_all st' ov (Or.inr rfl) v hv hnb (fun a' pa' h => by dsimp only [ov] at h; cases h; exact hne))
          (fun st' => hz5_all st' ov (Or.inr rfl))
          (hZ7_inst ov (Or.inr rfl))
        have hb6 := caseC_bound6 (σu := σu) hd hL hb hε hε1 hσ hσ1 hσε hr_eff hr_eff_le2 hM0 hMl0 hCz7 hCsw1 hCsw2
          hCabs1 hCabs2 habs1 habs2 hlC_bdd hblkA_eff hblkC_eff hbal hq_leaf hroot halen haz
          hball_all (fun ov' hov' u hu hru hnb huq => (hZ7_inst ov' hov' u hu hru hnb huq).1)
          hsw1_st hsw2_inst
        exact ⟨hb4.trans (mul_le_mul_of_nonneg_right hC4_le (dpow_nonneg n _)),
          hb5.trans (mul_le_mul_of_nonneg_right hC5_le (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)),
          hb6.trans (mul_le_mul_of_nonneg_right hC6_le (dpow_nonneg n _))⟩
  -- Now dispatch the 4 cases `.a`, `.b`, `.d`, `.c` of `k4case2` for both single-eval and `∇_q`
  constructor
  · intro g z
    cases hcase : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) with
    | a =>
        obtain ⟨_, ha_nil, horig⟩ := k4case2_cur_to_orig.1 hcase
        have hK0 : z4K L b Bbuf ω (some g) T0 J stopped st σu σs w z = 0 := by simp [z4K, hcase]
        have hKO0 : z4KOrig L b Bbuf ω (some g) T0 J st σu σs z = 0 := by simp [z4KOrig, k4C, horig]
        have hDO0 : z4DO_K L b Bbuf ω (some g) T0 J stopped st σu σs w z = 0 := by simp [z4DO_K, hK0, hKO0]
        have hDel : z4Delta L b Bbuf ω g T0 J stopped st σu σs w z = -z4K L b Bbuf ω none T0 J stopped st σu σs w z := by
          simp [z4Delta, hK0]
        have hsu : switchUnionLen L Bbuf ω g J [z] = unionLen [z] := by
          simp [switchUnionLen, switchRoute, ha_nil, unionLen_nil_cons]
        refine ⟨by rw [hK0, norm_zero]; exact mul_nonneg hC0 (dpow_nonneg n _),
          by rw [hDO0, norm_zero]; exact mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => dpow_nonneg n _),
          by rw [hDel, norm_neg, hsu]; exact (hU_inst.1 z).1.trans (mul_le_mul_of_nonneg_right hCU_le (dpow_nonneg n _))⟩
    | b =>
        have horig := k4case2_cur_to_orig.2.1 hcase
        have hKe : z4K L b Bbuf ω (some g) T0 J stopped st σu σs w z = z4K L b Bbuf ω none T0 J stopped st σu σs w z := by
          simp [z4K, hcase]
        have hKOe : z4KOrig L b Bbuf ω (some g) T0 J st σu σs z = z4KOrig L b Bbuf ω none T0 J st σu σs z := by
          simp [z4KOrig, k4C, horig]
        have hDOe : z4DO_K L b Bbuf ω (some g) T0 J stopped st σu σs w z = z4DO_K L b Bbuf ω none T0 J stopped st σu σs w z := by
          simp [z4DO_K, hKe, hKOe]
        have hDel0 : z4Delta L b Bbuf ω g T0 J stopped st σu σs w z = 0 := by simp [z4Delta, hKe]
        refine ⟨by rw [hKe]; exact (hU_inst.1 z).1.trans (mul_le_mul_of_nonneg_right hCU_le (dpow_nonneg n _)),
          by rw [hDOe]; exact (hU_inst.1 z).2.trans (mul_le_mul_of_nonneg_right hCU_le (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)),
          by rw [hDel0, norm_zero]; exact mul_nonneg hC0 (dpow_nonneg n _)⟩
    | d =>
        obtain ⟨horig, y, hy_st, hy_a⟩ := k4case2_cur_to_orig.2.2.1 hcase
        have hyS : y ∈ S := stoppedFn_eq_true_iff.1 hy_st
        have hcaseF : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => (fun _ => false) p = true) = .c := by
          simpa using horig
        have hKe : z4K L b Bbuf ω (some g) T0 J stopped st σu σs w z = z4K L b Bbuf ω none T0 J stopped st σu σs w z := by
          simp [z4K, hcase]
        have hDel0 : z4Delta L b Bbuf ω g T0 J stopped st σu σs w z = 0 := by simp [z4Delta, hKe]
        have hDO_eq : z4DO_K L b Bbuf ω (some g) T0 J stopped st σu σs w z =
            z4DO_K L b Bbuf ω none T0 J stopped st σu σs w z -
            ((k3C L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) (some (k4a L Bbuf ω g J, pN n)) σu σs z -
              k3C L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) none σu σs z : ℝ) : ℂ) := by
          simp only [z4DO_K, hKe, z4KOrig, k4C, horig, Complex.ofReal_sub]; ring
        have hk6_sw := (hK6_all.2.2.1 T0 hbal (fun _ => false) hStopF st σu σs
          (by rw [actT, shortAt_false]; exact TFeas_promAt hFeas) Bbuf ω g J hcaseF z).2
        simp only [actT, shortAt_false] at hk6_sw
        have hdp_le : dpow n ((1 - ε) * (unionLen [z, k4a L Bbuf ω g J] : ℝ)) ≤
            ∑ y' ∈ S, dpow n ((1 - ε) * (unionLen [z, y'] : ℝ)) := by
          have h1 : dpow n ((1 - ε) * (unionLen [z, k4a L Bbuf ω g J] : ℝ)) ≤
              dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) :=
            dpow_antitone hd (mul_le_mul_of_nonneg_left (by exact_mod_cast unionLen_pair_mono_right hy_a) (by linarith))
          exact h1.trans (Finset.single_le_sum (f := fun y' => dpow n ((1 - ε) * (unionLen [z, y'] : ℝ)))
            (fun _ _ => dpow_nonneg n _) hyS)
        refine ⟨by rw [hKe]; exact (hU_inst.1 z).1.trans (mul_le_mul_of_nonneg_right hCU_le (dpow_nonneg n _)), ?_,
          by rw [hDel0, norm_zero]; exact mul_nonneg hC0 (dpow_nonneg n _)⟩
        rw [hDO_eq]
        have htri := norm_sub_le (z4DO_K L b Bbuf ω none T0 J stopped st σu σs w z)
          (((k3C L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) (some (k4a L Bbuf ω g J, pN n)) σu σs z -
            k3C L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) none σu σs z : ℝ) : ℂ))
        rw [Complex.norm_real, Real.norm_eq_abs] at htri
        have h2 : |k3C L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) (some (k4a L Bbuf ω g J, pN n)) σu σs z -
            k3C L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) none σu σs z| ≤
            C_K6 * ∑ y' ∈ S, dpow n ((1 - ε) * (unionLen [z, y'] : ℝ)) :=
          hk6_sw.trans (mul_le_mul_of_nonneg_left hdp_le hCK6)
        have h1 := (hU_inst.1 z).2
        calc _ ≤ (C_U + C_K6) * ∑ y' ∈ S, dpow n ((1 - ε) * (unionLen [z, y'] : ℝ)) := by linarith
          _ ≤ C * ∑ y' ∈ S, dpow n ((1 - ε) * (unionLen [z, y'] : ℝ)) :=
              mul_le_mul_of_nonneg_right hCUK6_le (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
    | c => exact (hCaseC_core g hcase).1 z
  · intro q hq_leaf g z
    cases hcase : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) with
    | a =>
        obtain ⟨_, ha_nil, horig⟩ := k4case2_cur_to_orig.1 hcase
        have hK0 : ∀ st', z4K L b Bbuf ω (some g) T0 J stopped st' σu σs w z = 0 := fun _ => by simp [z4K, hcase]
        have hKO0 : ∀ st', z4KOrig L b Bbuf ω (some g) T0 J st' σu σs z = 0 := fun _ => by simp [z4KOrig, k4C, horig]
        have hDO0 : ∀ st', z4DO_K L b Bbuf ω (some g) T0 J stopped st' σu σs w z = 0 := fun st' => by simp [z4DO_K, hK0, hKO0]
        have hDel : nablaQ (fun st' => z4Delta L b Bbuf ω g T0 J stopped st' σu σs w z) st q =
            -nablaQ (fun st' => z4K L b Bbuf ω none T0 J stopped st' σu σs w z) st q := by
          dsimp only [nablaQ, z4Delta]; rw [hK0, hK0]; ring
        have hsu : switchUnionLen L Bbuf ω g J [z, q] = unionLen [z, q] := by
          simp [switchUnionLen, switchRoute, ha_nil, unionLen_nil_cons]
        refine ⟨by simp only [nablaQ, hK0, sub_self, norm_zero]; exact mul_nonneg hC0 (dpow_nonneg n _),
          by simp only [nablaQ, hDO0, sub_self, norm_zero]; exact mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => dpow_nonneg n _),
          by rw [hDel, norm_neg, hsu]; exact (hU_inst.2.1 q hq_leaf z).1.trans (mul_le_mul_of_nonneg_right hCU_le (dpow_nonneg n _))⟩
    | b =>
        have horig := k4case2_cur_to_orig.2.1 hcase
        have hKe : ∀ st', z4K L b Bbuf ω (some g) T0 J stopped st' σu σs w z =
            z4K L b Bbuf ω none T0 J stopped st' σu σs w z := fun _ => by simp [z4K, hcase]
        have hKOe : ∀ st', z4KOrig L b Bbuf ω (some g) T0 J st' σu σs z =
            z4KOrig L b Bbuf ω none T0 J st' σu σs z := fun _ => by simp [z4KOrig, k4C, horig]
        have hDOe : ∀ st', z4DO_K L b Bbuf ω (some g) T0 J stopped st' σu σs w z =
            z4DO_K L b Bbuf ω none T0 J stopped st' σu σs w z := fun st' => by simp [z4DO_K, hKe, hKOe]
        have hDel0 : ∀ st', z4Delta L b Bbuf ω g T0 J stopped st' σu σs w z = 0 := fun st' => by simp [z4Delta, hKe]
        refine ⟨by rw [show (fun st' => z4K L b Bbuf ω (some g) T0 J stopped st' σu σs w z) =
              (fun st' => z4K L b Bbuf ω none T0 J stopped st' σu σs w z) from funext hKe]; exact (hU_inst.2.1 q hq_leaf z).1.trans (mul_le_mul_of_nonneg_right hCU_le (dpow_nonneg n _)),
          by rw [show (fun st' => z4DO_K L b Bbuf ω (some g) T0 J stopped st' σu σs w z) =
              (fun st' => z4DO_K L b Bbuf ω none T0 J stopped st' σu σs w z) from funext hDOe]; exact (hU_inst.2.1 q hq_leaf z).2.trans (mul_le_mul_of_nonneg_right hCU_le (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)),
          by simp only [nablaQ, hDel0, sub_self, norm_zero]; exact mul_nonneg hC0 (dpow_nonneg n _)⟩
    | d =>
        obtain ⟨horig, y, hy_st, hy_a⟩ := k4case2_cur_to_orig.2.2.1 hcase
        have hyS : y ∈ S := stoppedFn_eq_true_iff.1 hy_st
        have hKe : ∀ st', z4K L b Bbuf ω (some g) T0 J stopped st' σu σs w z =
            z4K L b Bbuf ω none T0 J stopped st' σu σs w z := fun _ => by simp [z4K, hcase]
        have hDel0 : ∀ st', z4Delta L b Bbuf ω g T0 J stopped st' σu σs w z = 0 := fun st' => by simp [z4Delta, hKe]
        have hDO_eq : nablaQ (fun st' => z4DO_K L b Bbuf ω (some g) T0 J stopped st' σu σs w z) st q =
            nablaQ (fun st' => z4DO_K L b Bbuf ω none T0 J stopped st' σu σs w z) st q -
            nablaQ (fun st' => (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false))
              (some (k4a L Bbuf ω g J, pN n)) σu σs z : ℂ) -
              (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) none σu σs z : ℂ)) st q := by
          dsimp only [nablaQ, z4DO_K]; rw [hKe, hKe]; simp only [z4KOrig, k4C, horig]; ring
        have hk6_q2 := (nablaQ_k3C_orig_bound hCK6 hbal hFeas horig hK6_all.2.2.2 (st := st) (q := q) (z := z)).2
        have hdp_le : dpow n ((1 - ε) * (unionLen [z, q, k4a L Bbuf ω g J] : ℝ)) ≤
            ∑ y' ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y'] : ℝ)) := by
          have h1 : dpow n ((1 - ε) * (unionLen [z, q, k4a L Bbuf ω g J] : ℝ)) ≤
              dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) :=
            dpow_antitone hd (mul_le_mul_of_nonneg_left (by exact_mod_cast unionLen_triple_mono_third hy_a) (by linarith))
          exact h1.trans (Finset.single_le_sum (f := fun y' => dpow n ((1 - ε) * (unionLen [z, q, y'] : ℝ)))
            (fun _ _ => dpow_nonneg n _) hyS)
        refine ⟨by rw [show (fun st' => z4K L b Bbuf ω (some g) T0 J stopped st' σu σs w z) =
              (fun st' => z4K L b Bbuf ω none T0 J stopped st' σu σs w z) from funext hKe]; exact (hU_inst.2.1 q hq_leaf z).1.trans (mul_le_mul_of_nonneg_right hCU_le (dpow_nonneg n _)), ?_,
          by simp only [nablaQ, hDel0, sub_self, norm_zero]; exact mul_nonneg hC0 (dpow_nonneg n _)⟩
        rw [hDO_eq]
        have htri := norm_sub_le
          (nablaQ (fun st' => z4DO_K L b Bbuf ω none T0 J stopped st' σu σs w z) st q)
          (nablaQ (fun st' => (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false))
            (some (k4a L Bbuf ω g J, pN n)) σu σs z : ℂ) -
            (k3C L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) none σu σs z : ℂ)) st q)
        have h1 := (hU_inst.2.1 q hq_leaf z).2
        have h2 := hk6_q2.trans (mul_le_mul_of_nonneg_left hdp_le hCK6)
        calc _ ≤ (C_U + C_K6) * ∑ y' ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y'] : ℝ)) := by linarith
          _ ≤ C * ∑ y' ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y'] : ℝ)) :=
              mul_le_mul_of_nonneg_right hCUK6_le (Finset.sum_nonneg fun _ _ => dpow_nonneg n _)
    | c => exact (hCaseC_core g hcase).2 q hq_leaf z

end MainTheorem

end CritFPTAS.SCShort

